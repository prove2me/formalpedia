-- Prove2me | solution 1 for OODLearnable.one_class_separate_learnable_iff
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:56:26.373621+00:00
-- url     : https://prove2.me/submissions/91a73ba3-f7d4-40c7-9841-9acc742b9db5

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin dim))}
    (h𝒳 : 𝒳.Finite) (ℓ : Fin (1 + 1) → Fin (1 + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (H : Set (𝒳 → Fin (1 + 1))) (hHmeas : ∀ h ∈ H, Measurable h) (hA1 : SeparateForOOD H)
    (hhin : (fun _ => (0 : Fin (1 + 1))) ∈ H) :
    IsLearnable ℓ (separateSpace : Set (Domain 𝒳 1)) H ↔
      {h : 𝒳 → Fin (1 + 1) | h ≠ fun _ => Fin.last 1} ⊆ H := by
  classical
  letI := h𝒳.fintype
  let A : Algorithm 𝒳 1 := fun n s x => if ∃ i, (s i).1 = x then 0 else Fin.last 1
  have mem (complete : {h : 𝒳 → Fin (1+1) | h ≠ fun _ => Fin.last 1} ⊆ H)
      (n) (hn : 1 ≤ n) (s) : A n s ∈ H := by
    apply complete
    intro eq
    let i : Fin n := ⟨0,hn⟩
    have := congrFun eq (s i).1
    simpa [A,show ∃ j, (s j).1 = (s i).1 from ⟨i,rfl⟩] using this
  have miss (D : Domain 𝒳 1) (n : ℕ) (x : 𝒳) :
      sampleMeasure D n {s | ∀ i, (s i).1 ≠ x} =
        ((D.DI : Measure (𝒳 × Fin 1)) {z | z.1 ≠ x}) ^ n := by
    have he : {s : Fin n → 𝒳 × Fin 1 | ∀ i, (s i).1 ≠ x} = Set.univ.pi (fun _ : Fin n => {z : 𝒳 × Fin 1 | z.1 ≠ x}) := by ext; simp
    rw [he,sampleMeasure,Measure.pi_pi]
    simp
  have decay (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
      ((n:ℝ)+1) * p * (1-p)^n ≤ 1 := by
    have bounds : ∀ n : ℕ, ((n:ℝ)+1)*p*(1-p)^n ≤ 1-(1-p)^(n+1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have small : (1-p)^(k+1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp') (by linarith : 1-p ≤ 1)
        have aux := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp')
        push_cast
        rw [pow_succ (1-p) (k+1)]
        have he : (1-p)^(k+1) = (1-p)^k*(1-p) := pow_succ _ _
        rw [he] at small aux ⊢
        nlinarith [mul_nonneg hp (sub_nonneg.mpr small)]
    exact (bounds n).trans (by have := pow_nonneg (sub_nonneg.mpr hp') (n+1); linarith)
  constructor
  · intro hL
    let 𝒟 : Set (Domain 𝒳 1) := separateSpace
    have h𝒟 : IsPriorUnknown 𝒟 := fun _ h _ => h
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
        have cont (g : 𝒳 → Fin (1+1)) : Continuous (fun t => alphaRisk ℓ D t g) := by
          have hi : riskIn ℓ D g ≤ M := by
            unfold riskIn
            exact (lintegral_mono (μ := (D.DI : Measure (𝒳 × Fin 1))) (fun (p : 𝒳 × Fin 1) => ENNReal.coe_le_coe.mpr (bound (g p.1) p.2.castSucc))).trans (by simp)
          have ho : riskOut ℓ D g ≤ M := by
            unfold riskOut
            exact (lintegral_mono (fun x => ENNReal.coe_le_coe.mpr (bound (g x) (Fin.last 1)))).trans (by simp)
          exact ((ENNReal.continuous_mul_const (lt_of_le_of_lt hi ENNReal.coe_lt_top).ne).comp
            (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))).add
            ((ENNReal.continuous_mul_const (lt_of_le_of_lt ho ENNReal.coe_lt_top).ne).comp ENNReal.continuous_ofReal)
        let F := fun k (s : Fin n → 𝒳 × Fin 1) => alphaRisk ℓ D (u k) (A n s)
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
    have linear : LinearCondition ℓ 𝒟 H := by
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
    have neg (D : Domain 𝒳 1) (hD : D ∈ 𝒟) (hfin : IsFiniteDiscrete D) (hout : 0 < ⨅ h ∈ H, riskOut ℓ D h) : ¬ IsLearnable ℓ 𝒟 H := by
      intro hL
      obtain ⟨A,ε,hA,hm,ht,hs⟩ := (prior.2.1 h𝒟).mp hL
      obtain ⟨t,ht0⟩ := hfin.2
      let μ := (D.DO : Measure 𝒳)
      have res : μ.restrict (↑t : Set 𝒳) = μ := Measure.restrict_eq_self_of_ae_mem (by exact ht0)
      have expand (g) : riskOut ℓ D g = ∑ x ∈ t, (ℓ (g x) (Fin.last 1) : ℝ≥0∞) * μ {x} := by
        have he := lintegral_finset (μ := μ) t (fun x => (ℓ (g x) (Fin.last 1) : ℝ≥0∞))
        rw [res] at he
        exact he
      have weights : ∑ x ∈ t, μ {x} = 1 := by
        have he := lintegral_finset (μ := μ) t (fun _ => (1 : ℝ≥0∞))
        rw [res] at he
        simpa [μ] using he.symm
      have step (n) (hn : 1 ≤ n) : (⨅ g ∈ H, riskOut ℓ D g) ≤ ENNReal.ofReal (ε n) := by
        haveI : IsProbabilityMeasure (sampleMeasure D n) := by unfold sampleMeasure; infer_instance
        let F (x : 𝒳) (s : Fin n → 𝒳 × Fin 1) : ℝ≥0∞ := ℓ (A n s x) (Fin.last 1) * (μ {x})
        have atom (x) : AEMeasurable (F x) (sampleMeasure D n) ∧
            ∫⁻ s, F x s ∂sampleMeasure D n ≤ ENNReal.ofReal (ε n) * μ {x} := by
          by_cases hz : μ {x} = 0
          · simp [F,hz]
          have hx : x ∈ μ.support := (Measure.mem_support_iff_forall x).mpr fun U hU =>
            (pos_iff_ne_zero.mpr hz).trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
          let E : Domain 𝒳 1 := {D with DO := ⟨Measure.dirac x,inferInstance⟩}
          have hE : E ∈ 𝒟 := by
            change Disjoint (marginalIn D).support (Measure.dirac x).support
            apply (show Disjoint (marginalIn D).support μ.support from hD).mono_right
            apply Set.Subset.trans (Measure.support_subset_of_isClosed (μ := Measure.dirac x) (t := ({x} : Set 𝒳)) isClosed_singleton (by simp))
            exact Set.singleton_subset_iff.mpr hx
          have hi := hs E hE 1 (by constructor <;> norm_num) n hn
          have ev (g) : riskOut ℓ E g = ℓ (g x) (Fin.last 1) := by simp [E,riskOut]
          obtain ⟨g,hg,ex⟩ := hA1 x
          have iz : (⨅ g ∈ H, riskOut ℓ E g) = 0 := le_antisymm ((iInf₂_le g hg).trans (by simp [ev,ex,(hℓ _ _).2 rfl])) bot_le
          simp only [alphaRisk,sub_self, ENNReal.ofReal_zero,zero_mul,ENNReal.ofReal_one,one_mul,zero_add,iz] at hi
          simp only [ev] at hi
          have hm' : AEMeasurable (fun s => (ℓ (A n s x) (Fin.last 1) : ℝ≥0∞)) (sampleMeasure D n) := hi.1
          refine ⟨hm'.mul_const _, ?_⟩
          simp only [F, mul_comm _ (μ {x}), lintegral_const_mul'' _ hm']
          exact mul_le_mul_right hi.2 _
        calc
          _ = ∫⁻ _, (⨅ g ∈ H, riskOut ℓ D g) ∂sampleMeasure D n := by simp
          _ ≤ ∫⁻ s, riskOut ℓ D (A n s) ∂sampleMeasure D n := lintegral_mono fun s => iInf₂_le _ (hA _ hn s)
          _ = ∫⁻ s, ∑ x ∈ t, F x s ∂sampleMeasure D n := lintegral_congr fun s => expand _
          _ = _ := lintegral_finsetSum' t (fun x _ => (atom x).1)
          _ ≤ ∑ x ∈ t, ENNReal.ofReal (ε n) * μ {x} := Finset.sum_le_sum fun x _ => (atom x).2
          _ = _ := by rw [← Finset.mul_sum,weights,mul_one]
      apply hout.not_ge
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (show Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht)
      exact (eventually_ge_atTop 1).mono step
    have realize (P : Finset (𝒳 × Fin 1)) (Q : Finset 𝒳)
        (hP : P.Nonempty) (hQ : Q.Nonempty)
        (sep : ∀ z ∈ P, z.1 ∉ Q) (g : 𝒳 → Fin (1+1)) (hg : g ∈ H)
        (perfect : ∀ z ∈ P, g z.1 = z.2.castSucc) :
        ∃ h ∈ H, (∀ z ∈ P, h z.1 = z.2.castSucc) ∧ ∀ x ∈ Q, h x = Fin.last 1 := by
      let U := ProbabilityTheory.uniformOn (P : Set (𝒳 × Fin 1))
      let V := ProbabilityTheory.uniformOn (Q : Set 𝒳)
      let D : Domain 𝒳 1 := ⟨⟨U,ProbabilityTheory.isProbabilityMeasure_uniformOn P.finite_toSet hP⟩,
        ⟨V,ProbabilityTheory.isProbabilityMeasure_uniformOn Q.finite_toSet hQ⟩,⟨0,by norm_num⟩⟩
      have au : ∀ᵐ z ∂U, z ∈ P := by
        rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff P.finite_toSet]
        ext z
        simp
      have av : ∀ᵐ x ∂V, x ∈ Q := by
        rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff Q.finite_toSet]
        ext x
        simp
      have hD : D ∈ separateSpace := by
        let B := P.image Prod.fst
        have sm : (marginalIn D).support ⊆ (B : Set 𝒳) := by
          apply Measure.support_subset_of_isClosed B.finite_toSet.isClosed
          change ∀ᵐ x ∂U.map Prod.fst, x ∈ B
          apply (ae_map_iff (p := fun x => x ∈ B) measurable_fst.aemeasurable B.measurableSet).mpr
          exact au.mono fun z hz => Finset.mem_image_of_mem _ hz
        exact (show Disjoint (B : Set 𝒳) (Q : Set 𝒳) from Set.disjoint_left.mpr (by
          rintro x hx hq
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
          exact sep z hz hq)).mono sm (Measure.support_subset_of_isClosed Q.finite_toSet.isClosed av)
      have hfin : IsFiniteDiscrete D := ⟨⟨P,au⟩,⟨Q,av⟩⟩
      have iz : (⨅ h ∈ H, riskIn ℓ D h) = 0 := by
        apply le_antisymm ((iInf₂_le g hg).trans ?_) bot_le
        apply le_of_eq
        unfold riskIn
        apply (lintegral_congr_ae (au.mono fun z hz => show (ℓ (g z.1) z.2.castSucc : ℝ≥0∞) = 0 by simp [perfect z hz,(hℓ _ _).2 rfl])).trans
        simp
      have oz : (⨅ h ∈ H, riskOut ℓ D h) = 0 := by
        apply le_antisymm (le_of_not_gt fun hp => neg D hD hfin hp hL) bot_le
      let c := ENNReal.ofReal (1/2:ℝ)
      have cz : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne'
      have eq := linear D hD (1/2) (by constructor <;> norm_num)
      simp only [iz,oz,mul_zero,add_zero] at eq
      let T := P.image Prod.fst ∪ Q
      let R (h : 𝒳 → Fin (1+1)) (x : T) := h x
      let S := R '' H
      have lift (v : S) : ∃ h ∈ H, R h = v.val := v.property
      choose rep hrep hrepEq using lift
      have same (h j : 𝒳 → Fin (1+1)) (he : R h = R j) : alphaRisk ℓ D (1/2) h = alphaRisk ℓ D (1/2) j := by
        have hx (x : 𝒳) (hx : x ∈ T) : h x = j x := congrFun he ⟨x,hx⟩
        unfold alphaRisk riskIn riskOut
        congr 2
        · exact lintegral_congr_ae (au.mono fun z hz => by simp only []; rw [hx z.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))])
        · exact lintegral_congr_ae (av.mono fun x hq => by simp only []; rw [hx x (Finset.mem_union_right _ hq)])
      letI : Nonempty S := ⟨⟨R g,⟨g,hg,rfl⟩⟩⟩
      obtain ⟨v,-,hmin⟩ := Finset.exists_min_image Finset.univ (fun v : S => alphaRisk ℓ D (1/2) (rep v)) Finset.univ_nonempty
      have he : alphaRisk ℓ D (1/2) (rep v) ≤ ⨅ h ∈ H, alphaRisk ℓ D (1/2) h := by
        refine le_iInf fun h => le_iInf fun hh => ?_
        let w : S := ⟨R h,⟨h,hh,rfl⟩⟩
        exact (hmin w (Finset.mem_univ _)).trans_eq (same _ _ (hrepEq w))
      rw [eq] at he
      have zero := le_antisymm he bot_le
      change ENNReal.ofReal (1-1/2:ℝ) * riskIn ℓ D (rep v) + c * riskOut ℓ D (rep v) = 0 at zero
      rw [show (1-1/2:ℝ)=1/2 by norm_num] at zero
      change c * _ + c * _ = 0 at zero
      simp [cz] at zero
      have ua : ∀ᵐ z ∂U, (ℓ (rep v z.1) z.2.castSucc : ℝ≥0∞) = 0 := by
        apply (lintegral_eq_zero_iff' ?_).mp zero.1
        exact ((measurable_of_finite (fun ij : Fin (1+1) × Fin (1+1) => (ℓ ij.1 ij.2 : ℝ≥0∞))).comp (((hHmeas _ (hrep v)).comp measurable_fst).prodMk ((measurable_of_finite Fin.castSucc).comp measurable_snd))).aemeasurable
      have va : ∀ᵐ x ∂V, (ℓ (rep v x) (Fin.last 1) : ℝ≥0∞) = 0 := by
        apply (lintegral_eq_zero_iff' ?_).mp zero.2
        exact ((measurable_of_finite (fun i => (ℓ i (Fin.last 1) : ℝ≥0∞))).comp (hHmeas _ (hrep v))).aemeasurable
      rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff P.finite_toSet] at ua
      rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff Q.finite_toSet] at va
      refine ⟨rep v,hrep v,fun z hz => (hℓ _ _).mp ?_,fun x hx => (hℓ _ _).mp ?_⟩
      · by_contra hn
        exact (Set.disjoint_iff_inter_eq_empty.mpr ua).le_bot ⟨hz,by simpa using hn⟩
      · by_contra hn
        exact (Set.disjoint_iff_inter_eq_empty.mpr va).le_bot ⟨hx,by simpa using hn⟩
    intro b hb
    by_cases all : b = fun _ => 0
    · exact all ▸ hhin
    let P := Finset.univ.filter (fun z : 𝒳 × Fin 1 => b z.1 = 0)
    let Q := Finset.univ.filter (fun x : 𝒳 => b x = Fin.last 1)
    have bp : ∃ x, b x ≠ Fin.last 1 := Function.ne_iff.mp hb
    have bq : ∃ x, b x ≠ 0 := Function.ne_iff.mp all
    obtain ⟨x,hx⟩ := bp
    obtain ⟨y,hy⟩ := bq
    have hx0 : b x = 0 := by exact (by decide : ∀ i : Fin 2, i ≠ 1 → i = 0) _ hx
    have hy1 : b y = Fin.last 1 := by exact (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ hy
    obtain ⟨h,hh,hi,ho⟩ := realize P Q ⟨(x,0),by simp [P,hx0]⟩ ⟨y,by simp [Q,hy1]⟩ (by
      intro z hz
      have he : b z.1 = 0 := (Finset.mem_filter.mp hz).2
      simp [Q,he]) (fun _ => 0) hhin (fun z _ => by have := Subsingleton.elim z.2 0; simp [this])
    convert hh using 1
    apply funext
    intro x
    by_cases e : b x = 0
    · simpa [e] using (hi (x,0) (by simp [P,e])).symm
    · have e' : b x = Fin.last 1 := by exact (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ e
      simp [e',ho x (by simp [Q,e'])]
  · intro complete
    let L : ℝ≥0 := ℓ (Fin.last 1) 0
    let M : ℝ := Fintype.card 𝒳 * (L:ℝ)
    have mpos : 0 ≤ M := by dsimp [M]; positivity
    refine ⟨A,fun n => M*(1/((n:ℝ)+1)),mem complete,?_,?_,?_⟩
    · intro i j hij
      dsimp
      gcongr
    · simpa using (tendsto_const_nhds (x := M)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro D hD n hn
      let μ := marginalIn D
      let τ := sampleMeasure D n
      haveI : IsProbabilityMeasure μ := by
        dsimp [μ,marginalIn]
        exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
      haveI : IsProbabilityMeasure τ := by dsimp [τ,sampleMeasure]; infer_instance
      have meas {β : Type} [MeasurableSpace β] (f : (Fin n → 𝒳 × Fin 1) → β) : Measurable f := measurable_of_finite f
      have aei : ∀ᵐ z ∂(D.DI : Measure (𝒳 × Fin 1)), z.1 ∈ μ.support := by
        apply ae_of_ae_map measurable_fst.aemeasurable
        exact Measure.support_mem_ae
      have aeS : ∀ᵐ s ∂τ, ∀ i, (s i).1 ∈ μ.support := by
        apply ae_all_iff.mpr
        intro i
        exact (measurePreserving_eval (fun _ : Fin n => (D.DI : Measure (𝒳 × Fin 1))) i).quasiMeasurePreserving.ae aei
      have oz : ∀ᵐ s ∂τ, riskOut ℓ D (A n s) = 0 := by
        filter_upwards [aeS] with s hs
        apply (lintegral_congr_ae ?_).trans (lintegral_zero)
        filter_upwards [Measure.support_mem_ae (μ := (D.DO : Measure 𝒳))] with x hx
        have no : ¬ ∃ i, (s i).1 = x := by
          rintro ⟨i,rfl⟩
          exact Set.disjoint_left.mp hD (hs i) hx
        simp [A,no,(hℓ _ _).2 rfl]
      have rle : ∫⁻ s, risk ℓ D (A n s) ∂τ ≤ ∫⁻ s, riskIn ℓ D (A n s) ∂τ := by
        refine lintegral_mono_ae (oz.mono fun s hz => ?_)
        simp only [risk,alphaRisk,hz,mul_zero,add_zero]
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by linarith [D.piOut.property.1]))
      have mx (x : 𝒳) : τ {s | ∀ i, (s i).1 ≠ x} = (1-μ {x})^n := by
        rw [show τ {s | ∀ i, (s i).1 ≠ x} = _ from miss D n x]
        congr 1
        have e : {z : 𝒳 × Fin 1 | z.1 ≠ x} = (Prod.fst ⁻¹' ({x} : Set 𝒳))ᶜ := rfl
        rw [e,measure_compl (measurable_fst (measurableSet_singleton _)) (measure_ne_top _ _),measure_univ]
        simp [μ,marginalIn,Measure.map_apply,measurable_fst]
      let F (x : 𝒳) (s : Fin n → 𝒳 × Fin 1) : ℝ≥0∞ :=
        {s : Fin n → 𝒳 × Fin 1 | ∀ i, (s i).1 ≠ x}.indicator (fun _ => (L : ℝ≥0∞)*μ {x}) s
      have expansion (s) : riskIn ℓ D (A n s) = ∑ x, F x s := by
        have lab (z : 𝒳 × Fin 1) : z.2.castSucc = 0 := by have := Subsingleton.elim z.2 0; simp [this]
        unfold riskIn
        simp_rw [lab]
        rw [← lintegral_map (measurable_of_finite (fun x => (ℓ (A n s x) 0 : ℝ≥0∞))) measurable_fst,lintegral_fintype]
        apply Finset.sum_congr rfl
        intro x _
        by_cases e : ∃ i, (s i).1 = x
        · simp [F,Set.indicator,A,e, not_forall.mpr (by simpa using e : ∃ i, ¬(s i).1 ≠ x),(hℓ _ _).2 rfl]
        · simp [F,Set.indicator,A,e,not_exists.mp e,L,μ,marginalIn]
      have each (x : 𝒳) : ∫⁻ s, F x s ∂τ ≤ ENNReal.ofReal ((L:ℝ)*(1/((n:ℝ)+1))) := by
        rw [show (∫⁻ s, F x s ∂τ) = _ from lintegral_indicator (Set.toFinite _).measurableSet _,setLIntegral_const,mx]
        have hp := prob_le_one (μ := μ) (s := ({x} : Set 𝒳))
        have pr : (μ {x}).toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp) hp
        have bound := decay (μ {x}).toReal ENNReal.toReal_nonneg pr n
        have small : (μ {x}).toReal*(1-(μ {x}).toReal)^n ≤ 1/((n:ℝ)+1) := by
          apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
          linarith only [bound,show (μ {x}).toReal*(1-(μ {x}).toReal)^n*((n:ℝ)+1) = ((n:ℝ)+1)*(μ {x}).toReal*(1-(μ {x}).toReal)^n by ring]
        apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
        rw [ENNReal.toReal_ofReal (by positivity)]
        simpa [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_sub_of_le hp,ENNReal.toReal_ofReal (by positivity : 0 ≤ (L:ℝ)*(1/((n:ℝ)+1))),mul_assoc] using mul_le_mul_of_nonneg_left small L.2
      refine ⟨(meas _).aemeasurable,rle.trans (le_trans ?_ le_add_self)⟩
      calc
        _ = ∫⁻ s, ∑ x, F x s ∂τ := lintegral_congr expansion
        _ = _ := lintegral_finsetSum _ (fun x _ => meas (F x))
        _ ≤ ∑ _x : 𝒳, ENNReal.ofReal ((L:ℝ)*(1/((n:ℝ)+1))) := Finset.sum_le_sum fun x _ => each x
        _ = _ := by simp [M, mul_assoc,ENNReal.ofReal_mul, nsmul_eq_mul]

end OODLearnable
