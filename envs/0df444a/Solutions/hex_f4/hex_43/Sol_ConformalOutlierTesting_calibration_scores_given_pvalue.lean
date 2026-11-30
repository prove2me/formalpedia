-- Prove2me | solution 1 for ConformalOutlierTesting.calibration_scores_given_pvalue
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:07:01.11892+00:00
-- url     : https://prove2.me/submissions/0cc19c5e-f727-4632-b72c-7933e959163c

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {n m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (ν : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (I : Finset (Fin m))
    (hI : ∀ j ∈ I, ν j = μ) (i : Fin m) (hi : i ∈ I)
    (k k' : ℕ) (hk' : 1 ≤ k') (hkk : k' ≤ k) (hk : k ≤ n + 1) :
    ∃ κ : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = (ProbabilityTheory.cond (scoreLaw (n := n) μ ν) {ω | margPvals ω i = (k : ℝ) / (n + 1)}).map
        (fun ω => orderStat ω.1) ∧
      κ.map Prod.snd = (ProbabilityTheory.cond (scoreLaw (n := n) μ ν) {ω | margPvals ω i = (k' : ℝ) / (n + 1)}).map
        (fun ω => orderStat ω.1) ∧
      ∀ᵐ x ∂κ, x.1 ≤ x.2 := by
  classical
  have pairLaw {d : ℕ} (ρ : Fin d → Measure ℝ) [∀ a, IsProbabilityMeasure (ρ a)]
      (a b : Fin d) (hab : a ≠ b) :
      MeasurePreserving (fun x : Fin d → ℝ => (x a, x b)) (Measure.pi ρ)
        ((ρ a).prod (ρ b)) := by
    have ind : iIndepFun (fun k (x : Fin d → ℝ) => x k) (Measure.pi ρ) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    refine ⟨by fun_prop, ?_⟩
    rw [(ind.indepFun hab).map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
      (measurable_pi_apply b).aemeasurable, (measurePreserving_eval ρ a).map_eq,
      (measurePreserving_eval ρ b).map_eq]
  have noTies (d : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin d => μ), Function.Injective x := by
    have h : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ≠ z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      exact Filter.Eventually.of_forall fun a => by simpa [eq_comm] using (μ.ae_ne a)
    have hs (a b : Fin d) : ∀ᵐ x ∂(Measure.pi fun _ : Fin d => μ), a ≠ b → x a ≠ x b := by
      by_cases hab : a = b
      · simp [hab]
      · exact ((pairLaw (fun _ => μ) a b hab).quasiMeasurePreserving.ae h).mono fun _ hx _ => hx
    filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hs a)] with x hx
    exact fun a b he => by_contra fun hn => hx a b hn he
  have pooledCount {d : ℕ} (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
      (hs : StrictMono (x ∘ σ)) (r : Fin d) :
      (Finset.univ.filter fun k => x k ≤ x (σ r)).card = r.val + 1 := by
    calc
      _ = ∑ k, (if x k ≤ x (σ r) then 1 else 0 : ℕ) := by simp
      _ = ∑ k, (if x (σ k) ≤ x (σ r) then 1 else 0 : ℕ) :=
        (Equiv.sum_comp σ (fun k => (if x k ≤ x (σ r) then 1 else 0 : ℕ))).symm
      _ = ∑ k, (if k ≤ r then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [show x (σ k) ≤ x (σ r) ↔ k ≤ r from hs.le_iff_le]
      _ = _ := by
        simp only [Finset.sum_boole, Nat.cast_id]
        rw [show (Finset.univ.filter fun k => k ≤ r) = Finset.Iic r by ext; simp]
        exact Fin.card_Iic r
  have sortMeas (d : ℕ) : Measurable (@orderStat d) := by
    intro B hB
    let A (σ : Equiv.Perm (Fin d)) := {x : Fin d → ℝ | Monotone (x ∘ σ) ∧ x ∘ σ ∈ B}
    have hm (σ : Equiv.Perm (Fin d)) : MeasurableSet (A σ) := by
      apply MeasurableSet.inter _ (hB.preimage (by fun_prop : Measurable (fun x : Fin d → ℝ => x ∘ σ)))
      change MeasurableSet {x : Fin d → ℝ | ∀ a b, a ≤ b → x (σ a) ≤ x (σ b)}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    convert MeasurableSet.iUnion hm using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨fun hx => ⟨Tuple.sort x, Tuple.monotone_sort x, hx⟩,
      fun ⟨σ,hm,hx⟩ => by
        change x ∘ Tuple.sort x ∈ B
        rwa [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]⟩
  let P := Measure.pi fun _ : Fin (n+1) => μ
  let Q := μ.prod (Measure.pi fun _ : Fin n => μ)
  let peel (a : Fin (n+1)) (x : Fin (n+1) → ℝ) := (x a, x ∘ a.succAbove)
  have hp (a) : MeasurePreserving (peel a) P Q :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) a
  let proj (ω : (Fin n → ℝ) × (Fin m → ℝ)) := (ω.2 i, ω.1)
  have hproj : MeasurePreserving proj (scoreLaw μ ν) Q := by
    have h := measurePreserving_eval ν i
    rw [hI i hi] at h
    exact Measure.measurePreserving_swap.comp ((MeasurePreserving.id _).prod h)
  let del (r : Fin (n+1)) (x : Fin (n+1) → ℝ) := orderStat x ∘ r.succAbove
  have md (r) : Measurable (del r) := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply _).comp (sortMeas _)
  have deletion (x : Fin (n+1) → ℝ) (r : Fin (n+1)) :
      orderStat ((peel (Tuple.sort x r) x).2) = del r x := by
    let σ := Tuple.sort x
    let a := σ r
    have ex (j : Fin n) : ∃ l, a.succAbove l = σ (r.succAbove j) :=
      Fin.exists_succAbove_eq (σ.injective.ne (Fin.succAbove_ne _ _))
    choose g hg using ex
    have inj : Function.Injective g := by
      intro j l h
      exact Fin.succAbove_right_injective (σ.injective ((hg j).symm.trans ((congrArg a.succAbove h).trans (hg l))))
    let e := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp inj)
    have he : (x ∘ a.succAbove) ∘ e = del r x := by
      funext j
      exact congrArg x (hg j)
    apply Eq.trans _ he
    exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr (he ▸ (Tuple.monotone_sort x).comp (Fin.strictMono_succAbove r).monotone)).symm
  let cnt (z : ℝ × (Fin n → ℝ)) := (Finset.univ.filter fun j => z.2 j ≤ z.1).card
  have rank (x : Fin (n+1) → ℝ) (hx : Function.Injective x) (r : Fin (n+1)) :
      cnt (peel (Tuple.sort x r) x) = r.val := by
    let a := Tuple.sort x r
    have H := pooledCount x (Tuple.sort x)
      ((Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)) r
    have E : (Finset.univ.filter fun j => x j ≤ x a).card = 1 + cnt (peel a x) := by
      calc
        _ = ∑ j, (if x j ≤ x a then 1 else 0 : ℕ) := by simp
        _ = _ := by rw [Fin.sum_univ_succAbove _ a]; simp [cnt, peel]
    change cnt (peel a x) = _
    change (Finset.univ.filter fun j => x j ≤ x a).card = _ at H
    omega
  have mc : Measurable cnt := by
    have h (j : Fin n) : Measurable (fun z : ℝ × (Fin n → ℝ) => if z.2 j ≤ z.1 then 1 else 0 : _ → ℕ) :=
      Measurable.ite (measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
        measurable_const measurable_const
    convert Finset.measurable_sum Finset.univ (fun j _ => h j) using 1
    funext z
    simp [cnt]
  let E (r : Fin (n+1)) := {z | cnt z = r.val}
  have mE (r) : MeasurableSet (E r) := measurableSet_eq_fun mc measurable_const
  let G (z : ℝ × (Fin n → ℝ)) := orderStat z.2
  have mG : Measurable G := (sortMeas _).comp measurable_snd
  have mass (r : Fin (n+1)) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
      P (del r ⁻¹' B) = (n+1 : ℕ) • Q (E r ∩ G ⁻¹' B) := by
    let S := E r ∩ G ⁻¹' B
    have hS : MeasurableSet S := (mE r).inter (hB.preimage mG)
    let D (a : Fin (n+1)) := peel a ⁻¹' S
    have label (x) (hx : Function.Injective x) (a : Fin (n+1)) :
        x ∈ D a ↔ a = Tuple.sort x r ∧ del r x ∈ B := by
      obtain ⟨t,rfl⟩ := (Tuple.sort x).surjective a
      change (cnt (peel (Tuple.sort x t) x) = r.val ∧ orderStat (peel (Tuple.sort x t) x).2 ∈ B) ↔ _
      rw [rank x hx t, deletion x t]
      simp only [Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
      constructor <;> rintro ⟨h,hb⟩
      · subst t
        exact ⟨rfl,hb⟩
      · have ht : t = r := by simpa using h
        subst t
        exact ⟨rfl,hb⟩
    have dis : Pairwise (fun a b => AEDisjoint P (D a) (D b)) := by
      intro a b hab
      change P (D a ∩ D b) = 0
      rw [← compl_compl (D a ∩ D b), ← mem_ae_iff]
      filter_upwards [noTies (n+1)] with x hx
      intro ⟨ha,hb⟩
      exact hab (((label x hx a).mp ha).1.trans ((label x hx b).mp hb).1.symm)
    calc
      _ = P (⋃ a, D a) := by
        apply measure_congr
        filter_upwards [noTies (n+1)] with x hx
        apply propext
        change del r x ∈ B ↔ x ∈ ⋃ a, D a
        rw [Set.mem_iUnion]
        exact ⟨fun h => ⟨_, (label x hx _).mpr ⟨rfl,h⟩⟩, fun ⟨a,h⟩ => ((label x hx a).mp h).2⟩
      _ = ∑ a, P (D a) := by rw [measure_iUnion₀ dis (fun a => (hS.preimage (hp a).measurable).nullMeasurableSet), tsum_fintype]
      _ = _ := by simp only [D, (hp _).measure_preimage hS.nullMeasurableSet, Finset.sum_const, Finset.card_univ, Fintype.card_fin, S]
  let R (a : ℕ) (ha : a ≤ n+1) : Fin (n+1) := ⟨a-1, by omega⟩
  have law (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ n+1) :
      P.map (del (R a hb)) = (ProbabilityTheory.cond (scoreLaw (n := n) μ ν)
        {ω | margPvals ω i = (a : ℝ)/(n+1)}).map (fun ω => orderStat ω.1) := by
    let r := R a hb
    have he : {ω | margPvals (n := n) ω i = (a : ℝ)/(n+1)} = proj ⁻¹' E r := by
      ext ω
      change (1 + (cnt (proj ω) : ℝ)) / (n+1) = (a : ℝ)/(n+1) ↔ cnt (proj ω) = a-1
      rw [div_left_inj' (by positivity : (n : ℝ)+1 ≠ 0)]
      constructor
      · intro h
        have hh : 1 + cnt (proj ω) = a := by exact_mod_cast h
        omega
      · intro h
        exact_mod_cast (show 1 + cnt (proj ω) = a by omega)
    have hu := mass r Set.univ MeasurableSet.univ
    have h1 : (n+1 : ENNReal) * Q (E r) = 1 := by simpa [nsmul_eq_mul, P] using hu.symm
    have hinv := ENNReal.eq_inv_of_mul_eq_one_left h1
    ext B hB
    rw [Measure.map_apply (md _) hB, Measure.map_apply (show Measurable (fun ω : (Fin n → ℝ) × (Fin m → ℝ) => orderStat ω.1) from (sortMeas _).comp measurable_fst) hB,
      he, ProbabilityTheory.cond_apply ((mE r).preimage hproj.measurable)]
    change P (del r ⁻¹' B) = ((scoreLaw μ ν) (proj ⁻¹' E r))⁻¹ * (scoreLaw μ ν) (proj ⁻¹' (E r ∩ G ⁻¹' B))
    rw [hproj.measure_preimage (mE r).nullMeasurableSet, hproj.measure_preimage ((mE r).inter (hB.preimage mG)).nullMeasurableSet, ← hinv, mass r B hB]
    simp [nsmul_eq_mul]
  let r := R k hk
  let r' := R k' (hkk.trans hk)
  let F (x : Fin (n+1) → ℝ) := (del r x, del r' x)
  have mf : Measurable F := (md r).prodMk (md r')
  refine ⟨P.map F, Measure.isProbabilityMeasure_map mf.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mf]
    exact law k (hk'.trans hkk) hk
  · rw [Measure.map_map measurable_snd mf]
    exact law k' hk' (hkk.trans hk)
  · apply (ae_map_iff mf.aemeasurable (measurableSet_le measurable_fst measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun x j => by
      apply Tuple.monotone_sort
      change r.succAbove j ≤ r'.succAbove j
      simp only [Fin.succAbove]
      split <;> split <;> simp_all [r, r', R, Fin.lt_def, Fin.le_def] <;> omega

end ConformalOutlierTesting
