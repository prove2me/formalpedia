-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.head_closeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:02:35.744715+00:00
-- url     : https://prove2.me/submissions/7420bd88-16fb-46e0-b922-57ce87087822

import Theorems.hex_00.hex_f0.Thm_IdentityTesting39_ExactRadius_eq_9_10_11_poisson
import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace HC

section gen
variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

noncomputable def pm (μ : Measure Ω) (x : Ω) : ℝ := (μ {x}).toReal

lemma pm_nonneg (μ : Measure Ω) (x : Ω) : 0 ≤ pm μ x := ENNReal.toReal_nonneg

lemma tsum_singleton_eq (μ : Measure Ω) : ∑' x, μ {x} = μ Set.univ := by
  have := μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  simpa using this

lemma hasSum_pm (μ : Measure Ω) [IsProbabilityMeasure μ] : HasSum (pm μ) 1 := by
  have h1 : ∑' x, μ {x} = 1 := by rw [tsum_singleton_eq]; exact measure_univ
  have hs : Summable (pm μ) := ENNReal.summable_toReal (by rw [h1]; exact ENNReal.one_ne_top)
  have : ∑' x, pm μ x = 1 := by
    unfold pm
    rw [← ENNReal.tsum_toReal_eq (fun x => measure_ne_top μ _), h1]; rfl
  rw [← this]; exact hs.hasSum

lemma summable_pm (μ : Measure Ω) [IsProbabilityMeasure μ] : Summable (pm μ) :=
  (hasSum_pm μ).summable

lemma tsum_pm (μ : Measure Ω) [IsProbabilityMeasure μ] : ∑' x, pm μ x = 1 :=
  (hasSum_pm μ).tsum_eq

lemma pm_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω) : pm μ x ≤ 1 := by
  unfold pm
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := {x}))

lemma measure_toReal_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) :
    (μ E).toReal = ∑' x, E.indicator (pm μ) x := by
  rw [← μ.tsum_indicator_apply_singleton E ((Set.to_countable E).measurableSet),
    ENNReal.tsum_toReal_eq]
  · congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx, pm]
  · intro x; by_cases hx : x ∈ E <;> simp [hx, measure_ne_top]

/-- Hellinger squared distance between the mass functions. -/
noncomputable def H2 (μ ν : Measure Ω) : ℝ :=
  ∑' x, (Real.sqrt (pm μ x) - Real.sqrt (pm ν x)) ^ 2

/-- Bhattacharyya coefficient. -/
noncomputable def BC (μ ν : Measure Ω) : ℝ :=
  ∑' x, Real.sqrt (pm μ x) * Real.sqrt (pm ν x)

variable (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Σ |a − b| ≤ 2 tv. -/
lemma l1_le_two_tv : ∑' x, |pm μ x - pm ν x| ≤ 2 * MarkovChainCLT.tvDist μ ν := by
  classical
  have hbdd : BddAbove {r | ∃ A : Set Ω, MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal|} := by
    refine ⟨1, ?_⟩
    rintro r ⟨B, _, rfl⟩
    have a1 : (μ B).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := μ) (s := B))
    have a2 : (ν B).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := ν) (s := B))
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ B), ENNReal.toReal_nonneg (a := ν B)]
  set E : Set Ω := {x | pm ν x < pm μ x}
  set F : Set Ω := {x | pm μ x < pm ν x}
  have hE : (μ E).toReal - (ν E).toReal ≤ MarkovChainCLT.tvDist μ ν :=
    le_trans (le_abs_self _) (le_csSup hbdd ⟨E, (Set.to_countable E).measurableSet, rfl⟩)
  have hF : (ν F).toReal - (μ F).toReal ≤ MarkovChainCLT.tvDist μ ν := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_sub_comm]
    exact le_csSup hbdd ⟨F, (Set.to_countable F).measurableSet, rfl⟩
  rw [measure_toReal_eq μ, measure_toReal_eq ν] at hE hF
  rw [← Summable.tsum_sub ((summable_pm μ).indicator E) ((summable_pm ν).indicator E)] at hE
  rw [← Summable.tsum_sub ((summable_pm ν).indicator F) ((summable_pm μ).indicator F)] at hF
  have hsum : ∑' x, |pm μ x - pm ν x| =
      ∑' x, (E.indicator (pm μ) x - E.indicator (pm ν) x) +
      ∑' x, (F.indicator (pm ν) x - F.indicator (pm μ) x) := by
    rw [← Summable.tsum_add (((summable_pm μ).indicator E).sub ((summable_pm ν).indicator E))
      (((summable_pm ν).indicator F).sub ((summable_pm μ).indicator F))]
    congr 1; ext x
    by_cases h1 : pm ν x < pm μ x
    · have h2 : ¬ pm μ x < pm ν x := not_lt.2 h1.le
      have hxE : x ∈ E := h1
      have hxF : x ∉ F := h2
      simp [hxE, hxF, abs_of_pos (sub_pos.2 h1)]
    · have hxE : x ∉ E := h1
      by_cases h2 : pm μ x < pm ν x
      · have hxF : x ∈ F := h2
        simp [hxE, hxF, abs_of_neg (sub_neg.2 h2)]
      · have hxF : x ∉ F := h2
        have : pm μ x = pm ν x := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
        simp [hxE, hxF, this]
  rw [hsum]; linarith


lemma summable_l1 : Summable (fun x => |pm μ x - pm ν x|) :=
  ((summable_pm μ).sub (summable_pm ν)).abs

/-- tv ≤ ℓ1/2 for probability measures. -/
lemma tv_le_half_l1 : MarkovChainCLT.tvDist μ ν ≤ (∑' x, |pm μ x - pm ν x|) / 2 := by
  classical
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨E, -, rfl⟩
  set d : Ω → ℝ := fun x => pm μ x - pm ν x with hd
  have hsd : Summable d := (summable_pm μ).sub (summable_pm ν)
  have hsum0 : ∑' x, d x = 0 := by
    rw [Summable.tsum_sub (summable_pm μ) (summable_pm ν), tsum_pm, tsum_pm]; ring
  have hE : (μ E).toReal - (ν E).toReal = ∑' x, E.indicator d x := by
    rw [measure_toReal_eq μ E, measure_toReal_eq ν E,
      ← Summable.tsum_sub ((summable_pm μ).indicator E) ((summable_pm ν).indicator E)]
    congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx, hd]
  have hsplit : ∑' x, E.indicator d x + ∑' x, Eᶜ.indicator d x = 0 := by
    rw [← Summable.tsum_add (hsd.indicator E) (hsd.indicator Eᶜ)]
    simp_rw [Set.indicator_self_add_compl_apply]; exact hsum0
  have hsa : Summable (fun x => |d x|) := hsd.abs
  have b1 : |∑' x, E.indicator d x| ≤ ∑' x, E.indicator (fun x => |d x|) x := by
    refine le_trans (norm_tsum_le_tsum_norm (hsd.indicator E).norm) ?_
    refine Summable.tsum_le_tsum (fun x => ?_) (hsd.indicator E).norm (hsa.indicator E)
    by_cases hx : x ∈ E <;> simp [hx]
  have b2 : |∑' x, Eᶜ.indicator d x| ≤ ∑' x, Eᶜ.indicator (fun x => |d x|) x := by
    refine le_trans (norm_tsum_le_tsum_norm (hsd.indicator Eᶜ).norm) ?_
    refine Summable.tsum_le_tsum (fun x => ?_) (hsd.indicator Eᶜ).norm (hsa.indicator Eᶜ)
    by_cases hx : x ∈ Eᶜ <;> simp [hx]
  have b3 : ∑' x, E.indicator (fun x => |d x|) x + ∑' x, Eᶜ.indicator (fun x => |d x|) x
      = ∑' x, |d x| := by
    rw [← Summable.tsum_add (hsa.indicator E) (hsa.indicator Eᶜ)]
    simp_rw [Set.indicator_self_add_compl_apply]
  have e2 : ∑' x, Eᶜ.indicator d x = - ∑' x, E.indicator d x := by linarith
  rw [e2, abs_neg] at b2
  rw [hE]
  have : ∑' x, |pm μ x - pm ν x| = ∑' x, |d x| := rfl
  rw [this]; linarith

/-- ℓ1 ≤ sqrt(χ² sum − 1). -/
lemma l1_le_sqrt_chi (hχ : ∑' x, μ {x} ^ 2 / ν {x} ≠ ∞) :
    ∑' x, |pm μ x - pm ν x| ≤ Real.sqrt ((∑' x, μ {x} ^ 2 / ν {x}).toReal - 1) := by
  classical
  set t : Ω → ℝ≥0∞ := fun x => μ {x} ^ 2 / ν {x} with ht
  have htne : ∀ x, t x ≠ ∞ := fun x =>
    ne_top_of_le_ne_top hχ (ENNReal.le_tsum (f := t) x)
  have habs : ∀ x, ν {x} = 0 → μ {x} = 0 := by
    intro x h0
    by_contra hne
    apply htne x
    simp only [ht, h0, ENNReal.div_zero (pow_ne_zero 2 hne)]
  set a : Ω → ℝ := fun x => (t x).toReal with ha
  have hsa : HasSum a (∑' x, t x).toReal := by
    rw [ENNReal.tsum_toReal_eq htne]
    exact (ENNReal.summable_toReal hχ).hasSum
  set f := pm μ; set g := pm ν
  -- pointwise identity
  have hpt : ∀ x, (f x - g x)^2 / g x = a x - 2 * f x + g x := by
    intro x
    by_cases h0 : ν {x} = 0
    · have h1 := habs x h0
      simp [f, g, a, ht, pm, h0, h1]
    · have hg : 0 < g x := ENNReal.toReal_pos h0 (measure_ne_top _ _)
      have : a x = f x ^ 2 / g x := by
        simp only [a, ht, f, g, pm, ENNReal.toReal_div, ENNReal.toReal_pow]
      rw [this]; field_simp; ring
  have hq : HasSum (fun x => (f x - g x)^2 / g x) ((∑' x, t x).toReal - 1) := by
    simp_rw [hpt]
    have := (hsa.sub ((hasSum_pm μ).mul_left 2)).add (hasSum_pm ν)
    rw [show (∑' x, t x).toReal - 1 = (∑' x, t x).toReal - 2 * 1 + 1 by ring]
    exact this
  have hq0 : ∀ x, 0 ≤ (f x - g x)^2 / g x := fun x => div_nonneg (sq_nonneg _) (pm_nonneg _ _)
  have hab : ∀ x, |f x - g x| = Real.sqrt (g x) * Real.sqrt ((f x - g x)^2 / g x) := by
    intro x
    by_cases h0 : ν {x} = 0
    · have h1 := habs x h0
      simp [f, g, pm, h0, h1]
    · have hg : 0 < g x := ENNReal.toReal_pos h0 (measure_ne_top _ _)
      rw [← Real.sqrt_mul hg.le, mul_div_cancel₀ _ hg.ne', Real.sqrt_sq_eq_abs]
  rw [tsum_congr hab]
  refine Real.tsum_le_of_sum_le (fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  intro s
  refine le_trans (Real.sum_sqrt_mul_sqrt_le s (fun x => pm_nonneg _ _) hq0) ?_
  have h1 : ∑ x ∈ s, g x ≤ 1 := by
    rw [← tsum_pm ν]; exact Summable.sum_le_tsum s (fun x _ => pm_nonneg _ _) (summable_pm ν)
  have h2 : ∑ x ∈ s, (f x - g x)^2 / g x ≤ (∑' x, t x).toReal - 1 := by
    rw [← hq.tsum_eq]; exact Summable.sum_le_tsum s (fun x _ => hq0 x) hq.summable
  calc Real.sqrt (∑ x ∈ s, g x) * Real.sqrt (∑ x ∈ s, (f x - g x)^2 / g x)
      ≤ 1 * Real.sqrt ((∑' x, t x).toReal - 1) := by
        apply mul_le_mul _ (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) zero_le_one
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    _ = _ := one_mul _

end gen

section prod

lemma tsum_prod_fin : ∀ (k : ℕ) (F : Fin k → ℕ → ℝ≥0∞),
    ∑' x : Fin k → ℕ, ∏ i, F i (x i) = ∏ i, ∑' m, F i m
  | 0, F => by simp
  | k+1, F => by
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_prod_fin k (fun i => F i.succ), ENNReal.tsum_mul_right]

lemma tsum_prod_pi {ι : Type} [Fintype ι] (F : ι → ℕ → ℝ≥0∞) :
    ∑' x : ι → ℕ, ∏ i, F i (x i) = ∏ i, ∑' m, F i m := by
  classical
  let e := Fintype.equivFin ι
  have h1 := tsum_prod_fin (Fintype.card ι) (fun j => F (e.symm j))
  rw [← (Equiv.piCongrLeft (fun _ => ℕ) e.symm).tsum_eq] at *
  have : ∀ y : Fin (Fintype.card ι) → ℕ,
      ∏ i, F i ((Equiv.piCongrLeft (fun _ => ℕ) e.symm) y i) = ∏ j, F (e.symm j) (y j) := by
    intro y
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Equiv.piCongrLeft_apply_apply]
  simp_rw [this, h1]
  exact e.symm.prod_comp (fun i => ∑' m, F i m)

/-- Real nonnegative version. -/
lemma tsum_prod_pi_real {ι : Type} [Fintype ι] (h : ι → ℕ → ℝ) (h0 : ∀ i m, 0 ≤ h i m)
    (hs : ∀ i, Summable (h i)) :
    HasSum (fun x : ι → ℕ => ∏ i, h i (x i)) (∏ i, ∑' m, h i m) := by
  have key : ∑' x : ι → ℕ, ENNReal.ofReal (∏ i, h i (x i)) =
      ENNReal.ofReal (∏ i, ∑' m, h i m) := by
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => h0 i _)]
    rw [tsum_prod_pi (fun i m => ENNReal.ofReal (h i m)), ENNReal.ofReal_prod_of_nonneg (fun i _ => tsum_nonneg (h0 i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (h0 i) (hs i)]
  have hne : ∑' x : ι → ℕ, ENNReal.ofReal (∏ i, h i (x i)) ≠ ∞ := by
    rw [key]; exact ENNReal.ofReal_ne_top
  have hsum := ENNReal.summable_toReal hne
  simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h0 i _)] at hsum
  convert hsum.hasSum using 1
  have k2 := congrArg ENNReal.toReal key
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => tsum_nonneg (h0 i))] at k2
  simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h0 i _)] at k2
  exact k2.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def L1 {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) : ℝ :=
  ∑' x, |(μ {x}).toReal - (ν {x}).toReal|

lemma pm_pi (P : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (P i)] (x : ι → ℕ) :
    pm (Measure.pi P) x = ∏ i, pm (P i) (x i) := by
  simp only [pm, Measure.pi_singleton, ENNReal.toReal_prod]

lemma L1_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : L1 μ μ = 0 := by
  simp [L1]

lemma L1_triangle {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ ν ρ : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : L1 μ ρ ≤ L1 μ ν + L1 ν ρ := by
  change ∑' x, |pm μ x - pm ρ x| ≤ ∑' x, |pm μ x - pm ν x| + ∑' x, |pm ν x - pm ρ x|
  rw [← Summable.tsum_add (summable_l1 μ ν) (summable_l1 ν ρ)]
  refine Summable.tsum_le_tsum (fun x => abs_sub_le _ _ _) (summable_l1 μ ρ)
    ((summable_l1 μ ν).add (summable_l1 ν ρ))

lemma L1_single (P Q : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (j : ι) (h : ∀ i, i ≠ j → P i = Q i) :
    L1 (Measure.pi P) (Measure.pi Q) = L1 (P j) (Q j) := by
  unfold L1
  set hh : ι → ℕ → ℝ := fun i m => if i = j then |pm (P j) m - pm (Q j) m| else pm (P i) m
  have h0 : ∀ i m, 0 ≤ hh i m := by
    intro i m; simp only [hh]; split_ifs
    · exact abs_nonneg _
    · exact pm_nonneg _ _
  have hs : ∀ i, Summable (hh i) := by
    intro i; simp only [hh]; split_ifs
    · exact summable_l1 _ _
    · exact summable_pm _
  have hpt : ∀ x : ι → ℕ, |((Measure.pi P) {x}).toReal - ((Measure.pi Q) {x}).toReal|
      = ∏ i, hh i (x i) := by
    intro x
    have e1 := pm_pi P x; have e2 := pm_pi Q x
    simp only [pm] at e1 e2
    rw [e1, e2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => (Q i {x i}).toReal) (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => hh i (x i)) (Finset.mem_univ j)]
    have hc : ∏ i ∈ Finset.univ.erase j, (Q i {x i}).toReal =
        ∏ i ∈ Finset.univ.erase j, (P i {x i}).toReal :=
      Finset.prod_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]
    have hd : ∏ i ∈ Finset.univ.erase j, hh i (x i) =
        ∏ i ∈ Finset.univ.erase j, (P i {x i}).toReal :=
      Finset.prod_congr rfl fun i hi => by simp [hh, Finset.ne_of_mem_erase hi, pm]
    rw [hc, hd, ← sub_mul, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg)]
    simp [hh, pm]
  rw [tsum_congr hpt, (tsum_prod_pi_real hh h0 hs).tsum_eq,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have : ∏ i ∈ Finset.univ.erase j, ∑' m, hh i m = 1 :=
    Finset.prod_eq_one fun i hi => by
      simp only [hh, Finset.ne_of_mem_erase hi, if_false]; exact tsum_pm _
  rw [this, mul_one]; simp [hh, pm]

lemma L1_pi_le (P Q : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    L1 (Measure.pi P) (Measure.pi Q) ≤ ∑ i, L1 (P i) (Q i) := by
  have key : ∀ S : Finset ι,
      ∀ _ : ∀ i, IsProbabilityMeasure (if i ∈ S then Q i else P i),
      L1 (Measure.pi P) (Measure.pi (fun i => if i ∈ S then Q i else P i)) ≤
        ∑ i ∈ S, L1 (P i) (Q i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [L1_self]
    | insert j S hj ih =>
      intro hI
      have hI0 : ∀ i, IsProbabilityMeasure (if i ∈ S then Q i else P i) := fun i => by
        split_ifs <;> infer_instance
      have h1 := ih hI0
      have h2 := L1_single (fun i => if i ∈ S then Q i else P i)
        (fun i => if i ∈ insert j S then Q i else P i) j (fun i hi => by
          simp [Finset.mem_insert, hi])
      simp only [hj, if_false, Finset.mem_insert, true_or, if_true] at h2
      rw [Finset.sum_insert hj]
      calc _ ≤ L1 (Measure.pi P) (Measure.pi (fun i => if i ∈ S then Q i else P i)) +
            L1 (Measure.pi (fun i => if i ∈ S then Q i else P i))
              (Measure.pi (fun i => if i ∈ insert j S then Q i else P i)) :=
            L1_triangle _ _ _
        _ ≤ _ := by
          have e : L1 (Measure.pi (fun i => if i ∈ S then Q i else P i))
              (Measure.pi (fun i => if i ∈ insert j S then Q i else P i)) = L1 (P j) (Q j) := by
            convert h2 using 3 <;> simp [Finset.mem_insert]
          rw [e]; linarith
  have := key Finset.univ (fun i => by simp; infer_instance)
  simpa using this

lemma chi_pi (H Q : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (H i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    ∑' x, (Measure.pi H) {x} ^ 2 / (Measure.pi Q) {x} =
      ∏ i, ∑' m, (H i) {m} ^ 2 / (Q i) {m} := by
  rw [← tsum_prod_pi]
  congr 1; ext x
  rw [Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_pow, div_eq_mul_inv,
    ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (measure_ne_top _ _)),
    ← Finset.prod_mul_distrib]
  simp [div_eq_mul_inv]

lemma chi_self (Q : Measure ℕ) [IsProbabilityMeasure Q] : ∑' m, Q {m} ^ 2 / Q {m} = 1 := by
  have : ∀ m, Q {m} ^ 2 / Q {m} = Q {m} := by
    intro m
    by_cases h0 : Q {m} = 0
    · simp [h0]
    · rw [pow_two, ENNReal.mul_div_cancel_right h0 (measure_ne_top _ _)]
  simp_rw [this]; rw [tsum_singleton_eq]; exact measure_univ

end prod

section tp
open IdentityTesting39.ExactRadius

lemma two_pt (w1 w2 x y : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w1 + w2 = 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    NonnegativeSecondMomentLaw (ENNReal.ofReal w1 • Measure.dirac x + ENNReal.ofReal w2 • Measure.dirac y) ∧
    ∀ f : ℝ → ℝ, ∫ u, f u ∂(ENNReal.ofReal w1 • Measure.dirac x + ENNReal.ofReal w2 • Measure.dirac y)
      = w1 * f x + w2 * f y := by
  have hI : ∀ f : ℝ → ℝ, ∫ u, f u ∂(ENNReal.ofReal w1 • Measure.dirac x + ENNReal.ofReal w2 • Measure.dirac y)
      = w1 * f x + w2 * f y := by
    intro f
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul]
  refine ⟨⟨⟨?_⟩, ?_, ?_⟩, hI⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1 h2, hs, ENNReal.ofReal_one]
  · rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure (by simp [hx]) _
    · exact Measure.ae_smul_measure (by simp [hy]) _
  · exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma tp_facts (lo hi p : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    NonnegativeSecondMomentLaw (twoPointLaw lo hi p) ∧
    scalarMean (twoPointLaw lo hi p) = tpMean lo hi p ∧
    scalarVariance (twoPointLaw lo hi p) = tpVar lo hi p ∧
    ∀ R : ℝ, |lo - tpMean lo hi p| ≤ R → |hi - tpMean lo hi p| ≤ R →
      ∀ᵐ u ∂(twoPointLaw lo hi p), |u - tpMean lo hi p| ≤ R := by
  obtain ⟨hN, hI⟩ := two_pt (1-p) p lo hi (by linarith) hp0 (by ring) hlo (by linarith)
  have hm : scalarMean (twoPointLaw lo hi p) = tpMean lo hi p := by
    unfold scalarMean twoPointLaw; rw [hI]; unfold tpMean; ring
  refine ⟨hN, hm, ?_, ?_⟩
  · unfold scalarVariance; rw [hm]; unfold twoPointLaw; rw [hI]; unfold tpMean tpVar; ring
  · intro R h1 h2
    unfold twoPointLaw
    rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure (by simp [h1]) _
    · exact Measure.ae_smul_measure (by simp [h2]) _

end tp

end HC

open IdentityTesting39.ExactRadius HC

theorem solution :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℝ) (i₀ : ι) (lo hi p : ι → ℝ) (A : Finset ι),
      0 < n → A ⊆ Finset.univ.erase i₀ →
      (∀ i, i ≠ i₀ → 0 ≤ lo i ∧ lo i ≤ hi i ∧ 0 ≤ p i ∧ p i ≤ 1) →
      (∀ i ∈ A, 0 < tpMean (lo i) (hi i) (p i) ∧
        n * max ((hi i - tpMean (lo i) (hi i) (p i))^2) ((lo i - tpMean (lo i) (hi i) (p i))^2) ≤
          tpMean (lo i) (hi i) (p i)) →
      let β := ∑ i ∈ Finset.univ.erase i₀, tpMean (lo i) (hi i) (p i)
      let r : ι → ℝ := fun i => if i = i₀ then 1 - β else tpMean (lo i) (hi i) (p i)
      MarkovChainCLT.tvDist
        (Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
          else scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i))))
        (poissonExperiment n r) ≤
      Real.sqrt (Real.exp (C * (n^2 * ∑ i ∈ A,
          (tpVar (lo i) (hi i) (p i))^2 / (tpMean (lo i) (hi i) (p i))^2)) - 1) +
        n^2 * ∑ i ∈ (Finset.univ.erase i₀) \ A, tpVar (lo i) (hi i) (p i) := by
  obtain ⟨h9, h10, -, -⟩ := eq_9_10_11_poisson
  obtain ⟨C0, hC0, hchi⟩ := h10 1 one_pos
  refine ⟨C0, hC0, ?_⟩
  intro ι _ _ n i₀ lo hi p A hn hA hlaw hAc β r
  have hi₀A : i₀ ∉ A := fun h => by simpa using hA h
  -- scalar facts
  have tpf : ∀ i, i ≠ i₀ → _ := fun i hne =>
    tp_facts (lo i) (hi i) (p i) (hlaw i hne).1 (hlaw i hne).2.1 (hlaw i hne).2.2.1 (hlaw i hne).2.2.2
  set P : ι → Measure ℕ := fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
    else scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i)) with hPdef
  set Q : ι → Measure ℕ := fun i => poissonMeasure (Real.toNNReal (n * r i)) with hQdef
  have hPprob : ∀ i, IsProbabilityMeasure (P i) := by
    intro i
    by_cases h : i = i₀
    · simp only [hPdef, h, if_true]; infer_instance
    · simp only [hPdef, h, if_false]; exact (h9 _ n (tpf i h).1 hn.le).1
  have hQprob : ∀ i, IsProbabilityMeasure (Q i) := fun i => by simp only [hQdef]; infer_instance
  have hPQ0 : P i₀ = Q i₀ := by simp [hPdef, hQdef, r]
  have hPi : ∀ i, i ≠ i₀ → P i = scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i)) :=
    fun i h => by simp [hPdef, h]
  have hQi : ∀ i, i ≠ i₀ → Q i = poissonMeasure (Real.toNNReal (n * tpMean (lo i) (hi i) (p i))) :=
    fun i h => by simp [hQdef, r, h]
  set H : ι → Measure ℕ := fun i => if i ∈ A then P i else Q i with hHdef
  have hHprob : ∀ i, IsProbabilityMeasure (H i) := fun i => by
    simp only [hHdef]; split_ifs
    · exact hPprob i
    · exact hQprob i
  change MarkovChainCLT.tvDist (Measure.pi P) (Measure.pi Q) ≤ _
  -- part 1: L1 (pi P) (pi H)
  have hoff : ∀ i, L1 (P i) (H i) ≤
      2 * (if i ∈ (Finset.univ.erase i₀) \ A then n^2 * tpVar (lo i) (hi i) (p i) else 0) := by
    intro i
    by_cases hiA : i ∈ A
    · have : H i = P i := by simp [hHdef, hiA]
      rw [this, L1_self, if_neg (by simp [hiA])]; simp
    · have hH : H i = Q i := by simp [hHdef, hiA]
      rw [hH]
      by_cases h0 : i = i₀
      · subst h0; rw [hPQ0, L1_self, if_neg (by simp)]; simp
      · have hmem : i ∈ (Finset.univ.erase i₀) \ A := by simp [h0, hiA]
        rw [if_pos hmem]
        have h2 := l1_le_two_tv (P i) (Q i)
        have h3 := (h9 _ n (tpf i h0).1 hn.le).2
        rw [(tpf i h0).2.1, (tpf i h0).2.2.1] at h3
        rw [← hPi i h0, ← hQi i h0] at h3
        have : L1 (P i) (Q i) = ∑' x, |pm (P i) x - pm (Q i) x| := rfl
        rw [this]; linarith
  have hpart1 : L1 (Measure.pi P) (Measure.pi H) ≤
      2 * (n^2 * ∑ i ∈ (Finset.univ.erase i₀) \ A, tpVar (lo i) (hi i) (p i)) := by
    refine le_trans (L1_pi_le P H) ?_
    refine le_trans (Finset.sum_le_sum fun i _ => hoff i) ?_
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  -- part 2: χ²
  set x : ι → ℝ := fun i => C0 * n^2 * (tpVar (lo i) (hi i) (p i))^2 / (tpMean (lo i) (hi i) (p i))^2
    with hxdef
  have hx0 : ∀ i, 0 ≤ x i := fun i => by
    simp only [hxdef]; apply div_nonneg _ (sq_nonneg _)
    exact mul_nonneg (mul_nonneg hC0.le (sq_nonneg _)) (sq_nonneg _)
  have hfac : ∀ i, ∑' m, (H i) {m} ^ 2 / (Q i) {m} ≤
      if i ∈ A then ENNReal.ofReal (Real.exp (x i)) else 1 := by
    intro i
    by_cases hiA : i ∈ A
    · rw [if_pos hiA]
      have hne : i ≠ i₀ := fun h => hi₀A (h ▸ hiA)
      have hH : H i = scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i)) := by
        simp [hHdef, hiA, hPi i hne]
      rw [hH, hQi i hne]
      obtain ⟨hN, hm, hv, hae⟩ := tpf i hne
      obtain ⟨hpos, hmax⟩ := hAc i hiA
      set m := tpMean (lo i) (hi i) (p i)
      set R := Real.sqrt (max ((hi i - m)^2) ((lo i - m)^2))
      have hR2 : R^2 = max ((hi i - m)^2) ((lo i - m)^2) :=
        Real.sq_sqrt (le_trans (sq_nonneg _) (le_max_left _ _))
      have hRl : |lo i - m| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_max_right _ _)
      have hRh : |hi i - m| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_max_left _ _)
      have hc := (hchi (twoPointLaw (lo i) (hi i) (p i)) n R hN hn (by rw [hm]; exact hpos)
        (Real.sqrt_nonneg _) (by rw [hm]; exact hae R hRl hRh)
        (by rw [hm, hR2, div_le_one hpos]; linarith)).2
      rw [hm, hv] at hc
      have e1 : ∑' k, (scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i))) {k} ^ 2 /
          (poissonMeasure (Real.toNNReal (n * m))) {k} =
          onePlusChiSquare (scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i)))
            (poissonMeasure (Real.toNNReal (n * m))) := rfl
      rw [e1]
      calc _ ≤ 1 + chiSquare (scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i)))
            (poissonMeasure (Real.toNNReal (n * m))) := le_add_tsub
        _ ≤ 1 + ENNReal.ofReal (x i) := by gcongr
        _ = ENNReal.ofReal (1 + x i) := by rw [ENNReal.ofReal_add zero_le_one (hx0 i), ENNReal.ofReal_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (x i)])
    · rw [if_neg hiA]
      have hH : H i = Q i := by simp [hHdef, hiA]
      rw [hH, chi_self]
  set E := Real.exp (C0 * (n^2 * ∑ i ∈ A,
      (tpVar (lo i) (hi i) (p i))^2 / (tpMean (lo i) (hi i) (p i))^2)) with hE
  have hchiE : ∑' z, (Measure.pi H) {z} ^ 2 / (Measure.pi Q) {z} ≤ ENNReal.ofReal E := by
    rw [chi_pi]
    refine le_trans (Finset.prod_le_prod' fun i _ => hfac i) (le_of_eq ?_)
    rw [Finset.prod_ite_mem, Finset.univ_inter, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum, hE]
    congr 2
    simp only [hxdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hne : ∑' z, (Measure.pi H) {z} ^ 2 / (Measure.pi Q) {z} ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hchiE
  have hpart2 : L1 (Measure.pi H) (Measure.pi Q) ≤ Real.sqrt (E - 1) := by
    refine le_trans (l1_le_sqrt_chi (Measure.pi H) (Measure.pi Q) hne) ?_
    apply Real.sqrt_le_sqrt
    have := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hchiE
    linarith
  -- assemble
  have htv := tv_le_half_l1 (Measure.pi P) (Measure.pi Q)
  have htri := L1_triangle (Measure.pi P) (Measure.pi H) (Measure.pi Q)
  have hsq := Real.sqrt_nonneg (E - 1)
  change MarkovChainCLT.tvDist (Measure.pi P) (Measure.pi Q) ≤ L1 (Measure.pi P) (Measure.pi Q) / 2
    at htv
  linarith
