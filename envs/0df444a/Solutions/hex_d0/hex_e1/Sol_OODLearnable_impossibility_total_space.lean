-- Prove2me | solution 1 for OODLearnable.impossibility_total_space
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:54:34.801922+00:00
-- url     : https://prove2.me/submissions/177ed40b-a102-47d0-a090-3002ff4704c8

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin dim))} {K : ℕ}
    (ℓ : Fin (K + 1) → Fin (K + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (H : Set (𝒳 → Fin (K + 1))) (hHmeas : ∀ h ∈ H, Measurable h)
    (hφ : 1 < (phiComp H).encard) :
    ¬ IsLearnable ℓ (totalSpace : Set (Domain 𝒳 K)) H := by
  classical
  intro hL
  let 𝒟 : Set (Domain 𝒳 K) := totalSpace
  have h𝒟 : IsPriorUnknown 𝒟 := fun _ _ _ => Set.mem_univ _
  have linear : LinearCondition ℓ 𝒟 H := by
    classical
    have prior : (IsPriorUnknown (priorClosure 𝒟) ∧ 𝒟 ⊆ priorClosure 𝒟) ∧
      (IsPriorUnknown 𝒟 → (IsLearnable ℓ 𝒟 H ↔ IsStronglyLearnable ℓ 𝒟 H)) ∧
      (IsStronglyLearnable ℓ 𝒟 H ↔ IsLearnable ℓ (priorClosure 𝒟) H) := by
      classical
      have sub : 𝒟 ⊆ priorClosure 𝒟 := fun D hD => ⟨D, hD, D.piOut, rfl⟩
      have forward : IsStronglyLearnable ℓ 𝒟 H → IsLearnable ℓ (priorClosure 𝒟) H := by
        rintro ⟨A, ε, hA, hm, ht, h⟩
        refine ⟨A, ε, hA, hm, ht, ?_⟩
        rintro _ ⟨D,hD,a,rfl⟩ n hn
        exact h D hD a ⟨a.2.1,a.2.2.le⟩ n hn
      have back : IsLearnable ℓ (priorClosure 𝒟) H → IsStronglyLearnable ℓ 𝒟 H := by
        rintro ⟨A, ε, hA, hm, ht, h⟩
        refine ⟨A, ε, hA, hm, ht, ?_⟩
        intro D hD a ha n hn
        have interior (b : ℝ) (hb : b ∈ Set.Ico (0:ℝ) 1) :=
          h (withPrior D ⟨b,hb⟩) ⟨D,hD,⟨b,hb⟩,rfl⟩ n hn
        by_cases hlt : a < 1
        · exact interior a ⟨ha.1,hlt⟩
        have he : a = 1 := le_antisymm ha.2 (le_of_not_gt hlt)
        subst a
        obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0:ℝ) < 1)
        let M : ℝ≥0 := ∑ i, ∑ j, ℓ i j
        have bound (i j) : ℓ i j ≤ M := by
          exact (Finset.single_le_sum (f := ℓ i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun k => ∑ l, ℓ k l) (fun _ _ => zero_le) (Finset.mem_univ i))
        have cont (g : 𝒳 → Fin (K+1)) : Continuous (fun t => alphaRisk ℓ D t g) := by
          have hi : riskIn ℓ D g ≤ M := by
            unfold riskIn
            exact (lintegral_mono (μ := (D.DI : Measure (𝒳 × Fin K))) (fun (p : 𝒳 × Fin K) => ENNReal.coe_le_coe.mpr (bound (g p.1) p.2.castSucc))).trans (by simp)
          have ho : riskOut ℓ D g ≤ M := by
            unfold riskOut
            exact (lintegral_mono (fun x => ENNReal.coe_le_coe.mpr (bound (g x) (Fin.last K)))).trans (by simp)
          exact ((ENNReal.continuous_mul_const (lt_of_le_of_lt hi ENNReal.coe_lt_top).ne).comp
            (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))).add
            ((ENNReal.continuous_mul_const (lt_of_le_of_lt ho ENNReal.coe_lt_top).ne).comp ENNReal.continuous_ofReal)
        let F := fun k (s : Fin n → 𝒳 × Fin K) => alphaRisk ℓ D (u k) (A n s)
        have meas (k) : AEMeasurable (F k) (sampleMeasure D n) := (interior _ ⟨(hu k).1.le,(hu k).2⟩).1
        have lim (s) : Tendsto (fun k => F k s) atTop (𝓝 (alphaRisk ℓ D 1 (A n s))) :=
          ((cont _).tendsto 1).comp hlim
        refine ⟨aemeasurable_of_tendsto_metrizable_ae' meas (ae_of_all _ lim), ?_⟩
        simp only [ENNReal.iInf_add]
        refine le_iInf fun g => le_iInf fun hg => ?_
        calc
          _ = ∫⁻ s, liminf (fun k => F k s) atTop ∂sampleMeasure D n := lintegral_congr fun s => (lim s).liminf_eq.symm
          _ ≤ _ := lintegral_liminf_le' meas
          _ ≤ liminf (fun k => alphaRisk ℓ D (u k) g + ENNReal.ofReal (ε n)) atTop := by
            refine liminf_le_liminf ?_
            exact Eventually.of_forall fun k => (interior _ ⟨(hu k).1.le,(hu k).2⟩).2.trans
              (add_le_add (iInf₂_le g hg) le_rfl)
          _ = _ := ((((cont g).tendsto 1).comp hlim).add tendsto_const_nhds).liminf_eq
      refine ⟨⟨?_, sub⟩, ?_, ⟨forward, back⟩⟩
      · rintro _ ⟨D,hD,a,rfl⟩ b
        exact ⟨D,hD,b,rfl⟩
      · intro h
        have eq : priorClosure 𝒟 = 𝒟 := Set.Subset.antisymm (by
          rintro _ ⟨D,hD,a,rfl⟩
          exact h D hD a) sub
        rw [eq] at forward back
        exact ⟨back,forward⟩
    obtain ⟨A, ε, hA, -, ht, hs⟩ := prior.2.1 h𝒟 |>.mp hL
    intro D hD a ha
    let b := ENNReal.ofReal (1-a)
    let c := ENNReal.ofReal a
    let I := ⨅ h ∈ H, riskIn ℓ D h
    let O := ⨅ h ∈ H, riskOut ℓ D h
    let V := ⨅ h ∈ H, alphaRisk ℓ D a h
    change V = b*I+c*O
    apply le_antisymm
    · have step (n : ℕ) (hn : 1 ≤ n) : V ≤ b*(I+ENNReal.ofReal (ε n))+c*(O+ENNReal.ofReal (ε n)) := by
        have hi := hs D hD 0 (by constructor <;> norm_num) n hn
        have ho := hs D hD 1 (by constructor <;> norm_num) n hn
        simp [alphaRisk] at hi ho
        haveI : IsProbabilityMeasure (sampleMeasure D n) := by unfold sampleMeasure; infer_instance
        calc
          V = ∫⁻ _, V ∂sampleMeasure D n := by simp
          _ ≤ ∫⁻ s, alphaRisk ℓ D a (A n s) ∂sampleMeasure D n := lintegral_mono fun s => iInf₂_le _ (hA _ hn s)
          _ = _ := by
            unfold alphaRisk
            rw [lintegral_add_left' (hi.1.const_mul _) _, lintegral_const_mul'' _ hi.1, lintegral_const_mul'' _ ho.1]
          _ ≤ _ := add_le_add (mul_le_mul_right hi.2 b) (mul_le_mul_right ho.2 c)
      have he : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
      have tI : Tendsto (fun n => I + ENNReal.ofReal (ε n)) atTop (𝓝 I) := by simpa using (tendsto_const_nhds (x := I)).add he
      have tO : Tendsto (fun n => O + ENNReal.ofReal (ε n)) atTop (𝓝 O) := by simpa using (tendsto_const_nhds (x := O)).add he
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (((ENNReal.continuous_const_mul (a := b) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp tI).add ((ENNReal.continuous_const_mul (a := c) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp tO))
      exact (eventually_ge_atTop 1).mono step
    · exact le_iInf fun g => le_iInf fun hg => add_le_add
        (mul_le_mul_right (iInf₂_le g hg) b) (mul_le_mul_right (iInf₂_le g hg) c)
  obtain ⟨_, _, ⟨f,hf,rfl⟩, ⟨g,hg,rfl⟩, hne⟩ := Set.one_lt_encard_iff.mp hφ
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  change phi K (f x) ≠ phi K (g x) at hx
  obtain ⟨p,hp,q,hq,hp',hq'⟩ : ∃ p ∈ H, ∃ q ∈ H, p x ≠ Fin.last K ∧ q x = Fin.last K := by
    by_cases hfx : f x = Fin.last K <;> by_cases hgx : g x = Fin.last K
    · simp [phi,hfx,hgx] at hx
    · exact ⟨g,hg,f,hf,hgx,hfx⟩
    · exact ⟨f,hf,g,hg,hfx,hgx⟩
    · simp [phi,hfx,hgx] at hx
  obtain ⟨y,hy⟩ := Fin.exists_castSucc_eq.mpr hp'
  let D : Domain 𝒳 K := ⟨⟨Measure.dirac (x,y),inferInstance⟩,⟨Measure.dirac x,inferInstance⟩,⟨0,by norm_num⟩⟩
  have hi (h) : riskIn ℓ D h = ℓ (h x) y.castSucc := by simp [riskIn,D]
  have ho (h) : riskOut ℓ D h = ℓ (h x) (Fin.last K) := by simp [riskOut,D]
  have iz : (⨅ h ∈ H, riskIn ℓ D h) = 0 := by
    apply le_antisymm _ bot_le
    exact (iInf₂_le p hp).trans (by simp [hi,← hy,(hℓ _ _).2 rfl])
  have oz : (⨅ h ∈ H, riskOut ℓ D h) = 0 := by
    apply le_antisymm _ bot_le
    exact (iInf₂_le q hq).trans (by simp [ho,hq',(hℓ _ _).2 rfl])
  have eq := linear D (Set.mem_univ D) (1/2) (by constructor <;> norm_num)
  rw [iz,oz] at eq
  simp only [mul_zero,add_zero] at eq
  let v (i : Fin (K+1)) : ℝ≥0∞ := ENNReal.ofReal (1-(1/2:ℝ)) * ℓ i y.castSucc + ENNReal.ofReal (1/2:ℝ) * ℓ i (Fin.last K)
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have le : v i ≤ ⨅ h ∈ H, alphaRisk ℓ D (1/2) h := by
    refine le_iInf fun h => le_iInf fun _ => ?_
    simpa only [alphaRisk,hi,ho,v] using hmin (h x) (Finset.mem_univ _)
  rw [eq] at le
  have hz := le_antisymm le bot_le
  simp [v, mul_eq_zero] at hz
  grind [IsOODLoss, Fin.castSucc_ne_last]

end OODLearnable
