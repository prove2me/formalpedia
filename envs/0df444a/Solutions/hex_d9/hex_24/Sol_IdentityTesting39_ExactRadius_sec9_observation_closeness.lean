-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_observation_closeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:41.235811+00:00
-- url     : https://prove2.me/submissions/67b7f736-1a3d-4b33-ad7d-4ef4c1f96fa1

import Theorems.hex_7d.hex_87.Thm_IdentityTesting39_ExactRadius_poi_eq9_tv_bound
import Theorems.hex_32.hex_ef.Thm_IdentityTesting39_ExactRadius_poi_eq10_chi_square
import Theorems.hex_5b.hex_09.Thm_IdentityTesting39_ExactRadius_poi_eq11_hellinger_le_triangular
import Theorems.hex_13.hex_67.Thm_IdentityTesting39_ExactRadius_head_poisson_hellinger
import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DEFO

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

lemma sq_sqrt_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a + b := by
  have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

lemma sqrt_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ a + b := by
  have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, sq_nonneg (Real.sqrt a - Real.sqrt b)]

variable (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma summable_H2 : Summable (fun x => (Real.sqrt (pm μ x) - Real.sqrt (pm ν x)) ^ 2) :=
  Summable.of_nonneg_of_le (fun x => sq_nonneg _)
    (fun x => sq_sqrt_sub_le _ _ (pm_nonneg μ x) (pm_nonneg ν x))
    ((summable_pm μ).add (summable_pm ν))

lemma summable_BC : Summable (fun x => Real.sqrt (pm μ x) * Real.sqrt (pm ν x)) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun x => sqrt_mul_le _ _ (pm_nonneg μ x) (pm_nonneg ν x))
    ((summable_pm μ).add (summable_pm ν))

lemma H2_eq : H2 μ ν = 2 - 2 * BC μ ν := by
  have hpt : ∀ x, (Real.sqrt (pm μ x) - Real.sqrt (pm ν x)) ^ 2 =
      pm μ x + pm ν x - 2 * (Real.sqrt (pm μ x) * Real.sqrt (pm ν x)) := by
    intro x
    have h1 := Real.sq_sqrt (pm_nonneg μ x); have h2 := Real.sq_sqrt (pm_nonneg ν x)
    nlinarith
  unfold H2 BC
  simp_rw [hpt]
  rw [Summable.tsum_sub ((summable_pm μ).add (summable_pm ν)) ((summable_BC μ ν).mul_left 2),
    Summable.tsum_add (summable_pm μ) (summable_pm ν), tsum_pm, tsum_pm, tsum_mul_left]
  ring

lemma H2_nonneg : 0 ≤ H2 μ ν := tsum_nonneg fun x => sq_nonneg _

lemma BC_le_one : BC μ ν ≤ 1 := by
  have := H2_nonneg μ ν; rw [H2_eq] at this; linarith

lemma BC_nonneg : 0 ≤ BC μ ν :=
  tsum_nonneg fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- |μ E − ν E| ≤ Σ |a − b|. -/
lemma tv_le_l1 : MarkovChainCLT.tvDist μ ν ≤ ∑' x, |pm μ x - pm ν x| := by
  have hs : Summable (fun x => |pm μ x - pm ν x|) :=
    (((summable_pm μ).sub (summable_pm ν)).abs)
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨E, -, rfl⟩
  rw [measure_toReal_eq μ E, measure_toReal_eq ν E,
    ← Summable.tsum_sub ((summable_pm μ).indicator E) ((summable_pm ν).indicator E)]
  have hsE : Summable (fun x => E.indicator (pm μ) x - E.indicator (pm ν) x) :=
    ((summable_pm μ).indicator E).sub ((summable_pm ν).indicator E)
  refine le_trans (norm_tsum_le_tsum_norm hsE.norm) ?_
  refine Summable.tsum_le_tsum (fun x => ?_) hsE.norm hs
  by_cases hx : x ∈ E <;> simp [hx]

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

lemma H2_le_l1 : H2 μ ν ≤ ∑' x, |pm μ x - pm ν x| := by
  refine Summable.tsum_le_tsum (fun x => ?_) (summable_H2 μ ν)
    (((summable_pm μ).sub (summable_pm ν)).abs)
  have ha := pm_nonneg μ x; have hb := pm_nonneg ν x
  have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb
  have s1 := Real.sqrt_nonneg (pm μ x); have s2 := Real.sqrt_nonneg (pm ν x)
  have : pm μ x - pm ν x = (Real.sqrt (pm μ x) - Real.sqrt (pm ν x)) *
      (Real.sqrt (pm μ x) + Real.sqrt (pm ν x)) := by nlinarith
  rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (pm μ x) + Real.sqrt (pm ν x)), sq]
  rw [← abs_mul_abs_self (Real.sqrt (pm μ x) - Real.sqrt (pm ν x))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

lemma H2_le_two_tv : H2 μ ν ≤ 2 * MarkovChainCLT.tvDist μ ν :=
  le_trans (H2_le_l1 μ ν) (l1_le_two_tv μ ν)

lemma l1_le_H2 (t : ℝ) (ht : 0 < t) :
    ∑' x, |pm μ x - pm ν x| ≤ t / 2 * H2 μ ν + 2 / t := by
  have hpt : ∀ x, |pm μ x - pm ν x| ≤
      t / 2 * (Real.sqrt (pm μ x) - Real.sqrt (pm ν x)) ^ 2 + 1 / t * (pm μ x + pm ν x) := by
    intro x
    have ha := pm_nonneg μ x; have hb := pm_nonneg ν x
    have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb
    set A := Real.sqrt (pm μ x); set B := Real.sqrt (pm ν x)
    have s1 : 0 ≤ A := Real.sqrt_nonneg _; have s2 : 0 ≤ B := Real.sqrt_nonneg _
    have e : pm μ x - pm ν x = (A - B) * (A + B) := by nlinarith
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + B)]
    -- |A-B|(A+B) ≤ t/2 (A-B)^2 + 1/(2t) (A+B)^2 ≤ ... and (A+B)^2 ≤ 2(a+b)
    have key : |A - B| * (A + B) ≤ t / 2 * (A - B) ^ 2 + 1 / (2 * t) * (A + B) ^ 2 := by
      have habs : |A - B| ^ 2 = (A - B) ^ 2 := sq_abs _
      have e2 : t / 2 * (A - B) ^ 2 + 1 / (2 * t) * (A + B) ^ 2 - |A - B| * (A + B) =
          (t * |A - B| - (A + B)) ^ 2 / (2 * t) := by
        rw [← habs]; field_simp; ring
      have : 0 ≤ (t * |A - B| - (A + B)) ^ 2 / (2 * t) := by positivity
      linarith
    have hAB : (A + B) ^ 2 ≤ 2 * (pm μ x + pm ν x) := by nlinarith [sq_nonneg (A - B)]
    calc |A - B| * (A + B) ≤ t / 2 * (A - B) ^ 2 + 1 / (2 * t) * (A + B) ^ 2 := key
      _ ≤ t / 2 * (A - B) ^ 2 + 1 / (2 * t) * (2 * (pm μ x + pm ν x)) := by gcongr
      _ = _ := by field_simp
  have hsr : Summable (fun x => t / 2 * (Real.sqrt (pm μ x) - Real.sqrt (pm ν x)) ^ 2 +
      1 / t * (pm μ x + pm ν x)) :=
    ((summable_H2 μ ν).mul_left _).add (((summable_pm μ).add (summable_pm ν)).mul_left _)
  refine le_trans (Summable.tsum_le_tsum hpt (((summable_pm μ).sub (summable_pm ν)).abs) hsr) ?_
  rw [Summable.tsum_add ((summable_H2 μ ν).mul_left _) (((summable_pm μ).add (summable_pm ν)).mul_left _),
    tsum_mul_left, tsum_mul_left, Summable.tsum_add (summable_pm μ) (summable_pm ν), tsum_pm, tsum_pm]
  unfold H2; apply le_of_eq; field_simp; ring

/-- tv ≤ 2 √H2. -/
lemma tv_le_sqrt_H2 : MarkovChainCLT.tvDist μ ν ≤ 2 * Real.sqrt (H2 μ ν) := by
  have h0 := H2_nonneg μ ν
  have hl : ∀ t : ℝ, 0 < t → MarkovChainCLT.tvDist μ ν ≤ t / 2 * H2 μ ν + 2 / t :=
    fun t ht => le_trans (tv_le_l1 μ ν) (l1_le_H2 μ ν t ht)
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h, Real.sqrt_zero, mul_zero]
    by_contra hc
    push Not at hc
    set T := MarkovChainCLT.tvDist μ ν
    have := hl (4 / T) (by positivity)
    rw [← h, mul_zero, zero_add] at this
    have e : 2 / (4 / T) = T / 2 := by field_simp; ring
    rw [e] at this; linarith
  · have hs := Real.sqrt_pos.2 h
    have := hl (2 / Real.sqrt (H2 μ ν)) (by positivity)
    have e1 : 2 / Real.sqrt (H2 μ ν) / 2 * H2 μ ν = Real.sqrt (H2 μ ν) := by
      have := Real.mul_self_sqrt h0
      field_simp; nlinarith
    have e2 : 2 / (2 / Real.sqrt (H2 μ ν)) = Real.sqrt (H2 μ ν) := by field_simp
    rw [e1, e2] at this; linarith

lemma tsum_ofReal_BC (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑' x, ENNReal.ofReal (Real.sqrt (pm μ x) * Real.sqrt (pm ν x)) = ENNReal.ofReal (BC μ ν) := by
  rw [BC, ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (summable_BC μ ν)]

end gen

section tens
variable {ι : Type*} [Fintype ι] (μ ν : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)]

lemma pm_pi (x : ι → ℕ) : pm (Measure.pi μ) x = ∏ i, pm (μ i) (x i) := by
  unfold pm
  rw [Measure.pi_singleton, ENNReal.toReal_prod]

/-- ENNReal version of the Bhattacharyya terms. -/
lemma lintegral_ratio (i : ι) :
    ∫⁻ m, (if pm (ν i) m = 0 then 0 else
        ENNReal.ofReal (Real.sqrt (pm (μ i) m) / Real.sqrt (pm (ν i) m))) ∂(ν i) =
      ∑' m, ENNReal.ofReal (Real.sqrt (pm (μ i) m) * Real.sqrt (pm (ν i) m)) := by
  rw [lintegral_countable']
  congr 1; ext m
  have hν : ν i {m} = ENNReal.ofReal (pm (ν i) m) := by
    unfold pm; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hν]
  by_cases h : pm (ν i) m = 0
  · simp [h]
  · have hp : 0 < pm (ν i) m := lt_of_le_of_ne (pm_nonneg _ _) (Ne.symm h)
    have hs : 0 < Real.sqrt (pm (ν i) m) := Real.sqrt_pos.2 hp
    rw [if_neg h, ← ENNReal.ofReal_mul (div_nonneg (Real.sqrt_nonneg _) hs.le)]
    congr 1
    have := Real.mul_self_sqrt (pm_nonneg (ν i) m)
    field_simp
    rw [Real.sq_sqrt (pm_nonneg _ _)]

lemma BC_pi : BC (Measure.pi μ) (Measure.pi ν) = ∏ i, BC (μ i) (ν i) := by
  classical
  set h : ι → ℕ → ℝ≥0∞ := fun i m => if pm (ν i) m = 0 then 0 else
        ENNReal.ofReal (Real.sqrt (pm (μ i) m) / Real.sqrt (pm (ν i) m)) with hh
  have hind : iIndepFun (fun i (ω : ι → ℕ) => h i (ω i)) (Measure.pi ν) :=
    iIndepFun_pi (X := h) (fun i => (measurable_of_countable _).aemeasurable)
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi ν) Finset.univ
    (fun i (ω : ι → ℕ) => h i (ω i)) hind (fun i => measurable_of_countable _)
  -- left side
  have hL : ∫⁻ ω, ∏ i, h i (ω i) ∂(Measure.pi ν) =
      ∑' x : ι → ℕ, ENNReal.ofReal (Real.sqrt (pm (Measure.pi μ) x) * Real.sqrt (pm (Measure.pi ν) x)) := by
    rw [lintegral_countable']
    congr 1; ext x
    rw [Measure.pi_singleton, ← Finset.prod_mul_distrib, pm_pi, pm_pi,
      Real.sqrt_prod _ (fun i _ => pm_nonneg _ _), Real.sqrt_prod _ (fun i _ => pm_nonneg _ _),
      ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg
        (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hν : ν i {x i} = ENNReal.ofReal (pm (ν i) (x i)) := by
      unfold pm; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hν, hh]
    dsimp only
    by_cases hz : pm (ν i) (x i) = 0
    · simp [hz]
    · have hp : 0 < pm (ν i) (x i) := lt_of_le_of_ne (pm_nonneg _ _) (Ne.symm hz)
      have hs : 0 < Real.sqrt (pm (ν i) (x i)) := Real.sqrt_pos.2 hp
      rw [if_neg hz, ← ENNReal.ofReal_mul (div_nonneg (Real.sqrt_nonneg _) hs.le)]
      congr 1
      have := Real.mul_self_sqrt (pm_nonneg (ν i) (x i))
      field_simp
      rw [Real.sq_sqrt (pm_nonneg _ _)]
  have hR : ∀ i, ∫⁻ ω, h i (ω i) ∂(Measure.pi ν) =
      ∑' m, ENNReal.ofReal (Real.sqrt (pm (μ i) m) * Real.sqrt (pm (ν i) m)) := by
    intro i
    rw [← lintegral_ratio μ ν i]
    have := (measurePreserving_eval ν i).lintegral_comp (f := h i) (measurable_of_countable _)
    simpa using this
  rw [hL] at hprod
  simp_rw [hR] at hprod
  rw [tsum_ofReal_BC] at hprod
  simp_rw [tsum_ofReal_BC] at hprod
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => BC_nonneg (μ i) (ν i))] at hprod
  exact (ENNReal.ofReal_eq_ofReal_iff (BC_nonneg _ _)
    (Finset.prod_nonneg fun i _ => BC_nonneg _ _)).1 hprod

end tens

lemma one_sub_prod_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ c i)
    (h1 : ∀ i ∈ s, c i ≤ 1) : 1 - ∏ i ∈ s, c i ≤ ∑ i ∈ s, (1 - c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, c i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, c i ≤ 1 := Finset.prod_le_one (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
    nlinarith


/-- Pointwise Hellinger ≤ χ². -/
lemma H2_le_chi (P Q : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c : ℝ)
    (hc : 0 ≤ c) (h : chiSquare P Q ≤ ENNReal.ofReal c) : H2 P Q ≤ c := by
  have hPm : ∀ m, P {m} = ENNReal.ofReal (pm P m) := fun m => by
    unfold pm; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hQm : ∀ m, Q {m} = ENNReal.ofReal (pm Q m) := fun m => by
    unfold pm; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpt : ∀ m, ENNReal.ofReal ((Real.sqrt (pm P m) - Real.sqrt (pm Q m)) ^ 2) + 2 * P {m} ≤
      P {m} ^ 2 / Q {m} + Q {m} := by
    intro m
    have ha := pm_nonneg P m; have hb := pm_nonneg Q m
    rw [hPm, hQm]
    rcases eq_or_lt_of_le hb with hb0 | hbp
    · rw [← hb0]
      rcases eq_or_lt_of_le ha with ha0 | hap
      · simp [← ha0]
      · have : ENNReal.ofReal (pm P m) ^ 2 / ENNReal.ofReal 0 = ⊤ := by
          rw [ENNReal.ofReal_zero]
          exact ENNReal.div_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 hap).ne')
        rw [this, top_add]; exact le_top
    · rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_div_of_pos hbp,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ← ENNReal.ofReal_add (by positivity) hb]
      apply ENNReal.ofReal_le_ofReal
      have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb
      have s1 := Real.sqrt_nonneg (pm P m); have s2 := Real.sqrt_nonneg (pm Q m)
      set A := Real.sqrt (pm P m); set B := Real.sqrt (pm Q m)
      have hBp : 0 < B := Real.sqrt_pos.2 hbp
      rw [← h1, ← h2]
      have e : (A ^ 2) ^ 2 / B ^ 2 + B ^ 2 - (A - B) ^ 2 - 2 * A ^ 2 =
          (A - B) ^ 2 * (A ^ 2 + 2 * A * B) / B ^ 2 := by field_simp; ring
      have : 0 ≤ (A - B) ^ 2 * (A ^ 2 + 2 * A * B) / B ^ 2 := by positivity
      linarith
  have hsum := ENNReal.tsum_le_tsum hpt
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_singleton_eq,
    tsum_singleton_eq, measure_univ, measure_univ, mul_one] at hsum
  have h1 : onePlusChiSquare P Q ≤ ENNReal.ofReal c + 1 := by
    unfold chiSquare at h; exact tsub_le_iff_right.1 h
  unfold onePlusChiSquare at h1
  have h2 : ∑' m, ENNReal.ofReal ((Real.sqrt (pm P m) - Real.sqrt (pm Q m)) ^ 2) + 2 ≤
      ENNReal.ofReal c + 2 := by
    calc _ ≤ _ := hsum
      _ ≤ ENNReal.ofReal c + 1 + 1 := by gcongr
      _ = _ := by rw [add_assoc]; norm_num
  have h3 := (ENNReal.add_le_add_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 h2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => sq_nonneg _) (summable_H2 P Q)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h3

/-- The two-point scalar law of coordinate `i`. -/
noncomputable def twoLaw (ℓ u π : ℝ) : Measure ℝ :=
  ENNReal.ofReal π • Measure.dirac ℓ + ENNReal.ofReal (1 - π) • Measure.dirac u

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

lemma twoLaw_props (ℓ u π : ℝ) (hℓ : 0 ≤ ℓ) (hℓu : ℓ ≤ u) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    NonnegativeSecondMomentLaw (twoLaw ℓ u π) ∧
    scalarMean (twoLaw ℓ u π) = π * ℓ + (1 - π) * u ∧
    scalarVariance (twoLaw ℓ u π) = π * (1 - π) * (u - ℓ) ^ 2 ∧
    (∀ᵐ x ∂(twoLaw ℓ u π), |x - scalarMean (twoLaw ℓ u π)| ≤ u - ℓ) := by
  obtain ⟨hN, hI⟩ := two_pt π (1 - π) ℓ u hπ0 (by linarith) (by ring) hℓ (by linarith)
  have hm : scalarMean (twoLaw ℓ u π) = π * ℓ + (1 - π) * u := by
    unfold scalarMean twoLaw; rw [hI (fun x => x)]
  refine ⟨hN, hm, ?_, ?_⟩
  · unfold scalarVariance; rw [hm]; unfold twoLaw; rw [hI]; ring
  · rw [hm]; unfold twoLaw
    rw [ae_add_measure_iff]
    have hmeas : MeasurableSet {x : ℝ | |x - (π * ℓ + (1 - π) * u)| ≤ u - ℓ} :=
      measurableSet_le (by fun_prop) measurable_const
    constructor
    · refine Measure.ae_smul_measure ((ae_dirac_iff hmeas).2 ?_) _
      show |ℓ - (π * ℓ + (1 - π) * u)| ≤ u - ℓ
      rw [abs_le]; constructor <;> nlinarith
    · refine Measure.ae_smul_measure ((ae_dirac_iff hmeas).2 ?_) _
      show |u - (π * ℓ + (1 - π) * u)| ≤ u - ℓ
      rw [abs_le]; constructor <;> nlinarith

lemma mix_eq {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℝ) (F : (ι → Bool) → ι → ℝ)
    (ρ : Measure (ι → Bool)) :
    poissonMixture n (ρ.map F) = ∑ s, ρ {s} • poissonExperiment n (F s) := by
  have hF : Measurable F := measurable_of_countable F
  have hm : ∀ x : ι → ℕ, Measurable (fun p : ι → ℝ => ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i}) := by
    intro x
    simp_rw [poissonMeasure_singleton]
    apply Finset.measurable_prod
    intro i _
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Measurable.mul
    · exact (measurable_neg.comp (measurable_coe_nnreal_real.comp
        (measurable_real_toNNReal.comp (by fun_prop : Measurable fun p : ι → ℝ => n * p i)))).exp
    · exact (measurable_coe_nnreal_real.comp
        (measurable_real_toNNReal.comp (by fun_prop : Measurable fun p : ι → ℝ => n * p i))).pow_const _
  rw [Measure.ext_iff_singleton]
  intro x
  rw [poissonMixture, Measure.sum_smul_dirac_singleton, lintegral_map (hm x) hF,
    lintegral_fintype, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, poissonExperiment, Measure.pi_singleton, mul_comm]

lemma mix_pi {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℝ) (ℓ u π : ι → ℝ)
    [∀ i, SigmaFinite (scalarPoissonMixture n (twoLaw (ℓ i) (u i) (π i)))] :
    poissonMixture n (Measure.map (twoPointDraw ℓ u) (bernoulliProduct π)) =
      Measure.pi (fun i => scalarPoissonMixture n (twoLaw (ℓ i) (u i) (π i))) := by
  have hfin : ∀ i, IsFiniteMeasure (ENNReal.ofReal (π i) • Measure.dirac true +
      ENNReal.ofReal (1 - π i) • Measure.dirac false) := fun i =>
    ⟨by simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
  rw [mix_eq, Measure.ext_iff_singleton]
  intro x
  rw [Measure.pi_singleton, Measure.coe_finsetSum, Finset.sum_apply]
  have hS : ∀ i, scalarPoissonMixture n (twoLaw (ℓ i) (u i) (π i)) {x i} =
      ∑ b : Bool, (if b then ENNReal.ofReal (π i) else ENNReal.ofReal (1 - π i)) *
        poissonMeasure (Real.toNNReal (n * (if b then ℓ i else u i))) {x i} := by
    intro i
    rw [scalarPoissonMixture, Measure.sum_smul_dirac_singleton, twoLaw, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp [Fintype.sum_bool, smul_eq_mul]
  simp_rw [hS]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, poissonExperiment, Measure.pi_singleton, bernoulliProduct,
    Measure.pi_singleton, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold twoPointDraw
  cases s i <;> simp


lemma tv_abs_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ MarkovChainCLT.tvDist μ ν := by
  apply le_csSup
  · refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
    rintro r ⟨B, -, rfl⟩
    have h1 : (μ B).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have h2 : (ν B).toReal ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have := ENNReal.toReal_nonneg (a := μ B)
    have := ENNReal.toReal_nonneg (a := ν B)
    rw [abs_le]; constructor <;> linarith
  · exact ⟨A, hA, rfl⟩

lemma tv_triangle {X : Type*} [MeasurableSpace X] (μ ν ρ : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    MarkovChainCLT.tvDist μ ρ ≤ MarkovChainCLT.tvDist μ ν + MarkovChainCLT.tvDist ν ρ := by
  refine csSup_le ⟨|(μ ∅).toReal - (ρ ∅).toReal|, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  calc |(μ A).toReal - (ρ A).toReal|
      ≤ |(μ A).toReal - (ν A).toReal| + |(ν A).toReal - (ρ A).toReal| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (tv_abs_le μ ν hA) (tv_abs_le ν ρ hA)

/-- One coordinate: the Bhattacharyya defect is controlled by the collision cost. -/
lemma coord_bound (C₁ : ℝ) (hC₁pos : 0 < C₁)
    (hC₁ : ∀ (μ : Measure ℝ) (n R : ℝ), NonnegativeSecondMomentLaw μ →
        0 < n → 0 < scalarMean μ → 0 ≤ R →
        (∀ᵐ u ∂μ, |u-scalarMean μ| ≤ R) → n*R^2/scalarMean μ ≤ 1 →
        chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤
            ENNReal.ofReal (C₁*n^2*(scalarVariance μ)^2/(scalarMean μ)^2))
    (q ℓ u π n : ℝ) (hq : 0 ≤ q) (hℓ : 0 ≤ ℓ) (hℓq : ℓ ≤ q) (hqu : q ≤ u) (hπ0 : 1/2 ≤ π)
    (hπ1 : π ≤ 1)
    (hloc : π*(ℓ-q)^2+(1-π)*(u-q)^2 < q^2/4 → (u-ℓ)^2 ≤ 4*(π*(ℓ-q)^2+(1-π)*(u-q)^2))
    (hn : 0 < n) (hΦ : n^2 * collisionCost q (π*(ℓ-q)^2+(1-π)*(u-q)^2) ≤ 1/128) :
    1 - BC (scalarPoissonMixture n (twoLaw ℓ u π))
        (poissonMeasure (Real.toNNReal (n * (π*ℓ+(1-π)*u)))) ≤
      (5*C₁+5) * (n^2 * collisionCost q (π*(ℓ-q)^2+(1-π)*(u-q)^2)) := by
  set w := π*(ℓ-q)^2+(1-π)*(u-q)^2 with hw
  set r := π*ℓ+(1-π)*u with hr
  set Φ := collisionCost q w with hΦdef
  obtain ⟨hN, hm, hv, hae⟩ := twoLaw_props ℓ u π hℓ (hℓq.trans hqu) (by linarith) hπ1
  obtain ⟨hprob, htv⟩ := poi_eq9_tv_bound (twoLaw ℓ u π) n hN hn.le
  rw [hm] at htv
  set S := scalarPoissonMixture n (twoLaw ℓ u π)
  set P := poissonMeasure (Real.toNNReal (n * r))
  have hw0 : 0 ≤ w := by
    have : 0 ≤ 1 - π := by linarith
    positivity
  set v := π * (1 - π) * (u - ℓ) ^ 2 with hvdef
  have hwv : w = v + (r - q) ^ 2 := by rw [hw, hvdef, hr]; ring
  have hv0 : 0 ≤ v := by
    have : 0 ≤ 1 - π := by linarith
    positivity
  have hvw : v ≤ w := by rw [hwv]; nlinarith [sq_nonneg (r - q)]
  have hΦ0 : 0 ≤ Φ := by
    rw [hΦdef]; unfold collisionCost; positivity
  have hkey : 1 - BC S P = H2 S P / 2 := by rw [H2_eq]; ring
  have hn2 : 0 < n ^ 2 := by positivity
  have hX : 0 ≤ n ^ 2 * Φ := by positivity
  have e5 : (5*C₁+5) * (n ^ 2 * Φ) = 5 * C₁ * (n ^ 2 * Φ) + 5 * (n ^ 2 * Φ) := by ring
  have hden : ∀ x : ℝ, 0 < x → collisionCost q x = x ^ 2 / (q ^ 2 + x) := fun x _ => rfl
  by_cases hsmall : w < q ^ 2 / 4
  · have hq0 : 0 < q := by
      rcases eq_or_lt_of_le hq with h | h
      · rw [← h] at hsmall; norm_num at hsmall; linarith
      · exact h
    have hR := hloc hsmall
    have h1 : (r - q) ^ 2 < (q / 2) ^ 2 := by
      have : (q / 2) ^ 2 = q ^ 2 / 4 := by ring
      rw [this]; rw [hwv] at hsmall; linarith
    have hrq : q / 2 < r := by
      have := abs_lt.mp (abs_lt_of_sq_lt_sq h1 (by positivity)); linarith [this.1]
    have hqw : 0 ≤ q ^ 2 - 4 * w := by linarith
    have hΦlow : 4 * w ^ 2 ≤ 5 * q ^ 2 * Φ := by
      have hpos : 0 < q ^ 2 + w := by positivity
      have eΦ : 5 * q ^ 2 * Φ = 5 * q ^ 2 * w ^ 2 / (q ^ 2 + w) := by
        rw [hΦdef]; unfold collisionCost; ring
      rw [eΦ, le_div_iff₀ hpos]
      have := mul_nonneg (sq_nonneg w) hqw
      have e : 5 * q ^ 2 * w ^ 2 - 4 * w ^ 2 * (q ^ 2 + w) = w ^ 2 * (q ^ 2 - 4 * w) := by ring
      linarith
    have hnw : n * w ≤ q / 8 := by
      have h1 : 4 * (n * w) ^ 2 ≤ 5 * q ^ 2 * (n ^ 2 * Φ) := by
        have := mul_le_mul_of_nonneg_left hΦlow (sq_nonneg n)
        calc 4 * (n * w) ^ 2 = n ^ 2 * (4 * w ^ 2) := by ring
          _ ≤ n ^ 2 * (5 * q ^ 2 * Φ) := this
          _ = _ := by ring
      have h2 : (n * w) ^ 2 ≤ (q / 8) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hΦ (by positivity : 0 ≤ 5 * q ^ 2)
        have e : (q / 8) ^ 2 = q ^ 2 / 64 := by ring
        have hq2 := sq_nonneg q
        rw [e]; linarith
      exact (pow_le_pow_iff_left₀ (mul_nonneg hn.le hw0) (by positivity) two_ne_zero).1 h2
    have hr0 : 0 < r := by linarith
    have hratio : n * (u - ℓ) ^ 2 / r ≤ 1 := by
      rw [div_le_one hr0]
      have := mul_le_mul_of_nonneg_left hR hn.le
      linarith
    have hchi := hC₁ (twoLaw ℓ u π) n (u - ℓ) hN hn (by rw [hm]; exact hr0) (by linarith)
      hae (by rw [hm]; exact hratio)
    rw [hm, hv, ← hr] at hchi
    have hH := H2_le_chi S P _ (by positivity) hchi
    have hbound : C₁ * n ^ 2 * v ^ 2 / r ^ 2 ≤ 5 * C₁ * (n ^ 2 * Φ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : v ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hv0 hvw 2
      have h2 : q ^ 2 ≤ 4 * r ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ q / 2) hrq.le 2
        have e : (q / 2) ^ 2 = q ^ 2 / 4 := by ring
        linarith
      have h3 : 5 * q ^ 2 * Φ ≤ 5 * (4 * r ^ 2) * Φ := by
        have := mul_le_mul_of_nonneg_right h2 hΦ0; linarith
      have h4 : v ^ 2 ≤ 5 * Φ * r ^ 2 := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C₁ * n ^ 2)
      calc C₁ * n ^ 2 * v ^ 2 ≤ C₁ * n ^ 2 * (5 * Φ * r ^ 2) := h5
        _ = _ := by ring
    rw [hkey, e5]
    have : 0 ≤ 5 * (n ^ 2 * Φ) := by positivity
    have : 0 ≤ 5 * C₁ * (n ^ 2 * Φ) := by positivity
    linarith
  · push Not at hsmall
    have hwΦ : w ≤ 5 * Φ := by
      rcases eq_or_lt_of_le hw0 with h | h
      · rw [← h]; linarith
      · have hpos : 0 < q ^ 2 + w := by positivity
        have eΦ : 5 * Φ = 5 * w ^ 2 / (q ^ 2 + w) := by
          rw [hΦdef]; unfold collisionCost; ring
        rw [eΦ, le_div_iff₀ hpos]
        have := mul_le_mul_of_nonneg_left hsmall h.le
        have e : 5 * w ^ 2 - w * (q ^ 2 + w) = 4 * w * w - w * q ^ 2 := by ring
        have e2 : w * (q ^ 2 / 4) = w * q ^ 2 / 4 := by ring
        linarith
    have hH := H2_le_two_tv S P
    rw [hkey, e5]
    have h1 : MarkovChainCLT.tvDist S P ≤ n ^ 2 * v := by rw [← hv]; exact htv
    have h2 : n ^ 2 * v ≤ n ^ 2 * w := mul_le_mul_of_nonneg_left hvw (sq_nonneg n)
    have h3 : n ^ 2 * w ≤ n ^ 2 * (5 * Φ) := mul_le_mul_of_nonneg_left hwΦ (sq_nonneg n)
    have h4 : 0 ≤ 5 * C₁ * (n ^ 2 * Φ) := by positivity
    have e : n ^ 2 * (5 * Φ) = 5 * (n ^ 2 * Φ) := by ring
    linarith

theorem obs_closeness :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (q : ι → ℝ) (ε : ℝ) (ℓ u π : ι → ℝ) (n j : ℝ),
      ProbabilityVector q → PreparedLaws q ε ℓ u π → 0 < n → 0 ≤ j → j ≤ 1/128 →
      n * (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ j →
      n^2 * (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ j →
      MarkovChainCLT.tvDist (poissonMixture n (Measure.map (twoPointDraw ℓ u) (bernoulliProduct π)))
        (poissonExperiment n q) ≤ C * Real.sqrt j := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := poi_eq10_chi_square 1 one_pos
  set K₀ := 5 * C₁ + 5 with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  refine ⟨2 * Real.sqrt (2 * K₀) + 1, by positivity, ?_⟩
  intro ι _ q ε ℓ u π n j hq hP hn hj0 hj hT hΦ
  classical
  have hfacts := hP.1
  have hq0 : ∀ i, 0 ≤ q i := fun i => hq.1 i
  set S : ι → Measure ℕ := fun i => scalarPoissonMixture n (twoLaw (ℓ i) (u i) (π i)) with hSdef
  set P : ι → Measure ℕ := fun i =>
    poissonMeasure (Real.toNNReal (n * (π i * ℓ i + (1 - π i) * u i))) with hPdef
  have hNi : ∀ i, NonnegativeSecondMomentLaw (twoLaw (ℓ i) (u i) (π i)) := fun i =>
    (twoLaw_props (ℓ i) (u i) (π i) (hfacts i).1 ((hfacts i).2.1.trans (hfacts i).2.2.1)
      (by linarith [(hfacts i).2.2.2.1]) (hfacts i).2.2.2.2.1).1
  haveI hSprob : ∀ i, IsProbabilityMeasure (S i) := fun i => (poi_eq9_tv_bound _ n (hNi i) hn.le).1
  haveI : ∀ i, IsProbabilityMeasure (P i) := fun i => by rw [hPdef]; infer_instance
  have hmix : poissonMixture n (Measure.map (twoPointDraw ℓ u) (bernoulliProduct π)) =
      Measure.pi S := mix_pi n ℓ u π
  have hPEr : poissonExperiment n (twoPointMean ℓ u π) = Measure.pi P := rfl
  -- coordinate costs
  set Φ : ι → ℝ := fun i => collisionCost (q i) (twoPointDisplacement q ℓ u π i) with hΦdef
  have hΦ0 : ∀ i, 0 ≤ Φ i := by
    intro i
    have h := hfacts i
    have hw : 0 ≤ twoPointDisplacement q ℓ u π i := by
      unfold twoPointDisplacement
      have : 0 ≤ 1 - π i := by linarith [h.2.2.2.2.1]
      have : 0 ≤ π i := by linarith [h.2.2.2.1]
      positivity
    show 0 ≤ collisionCost _ _
    unfold collisionCost; positivity
  have hΦi : ∀ i, n ^ 2 * Φ i ≤ j := by
    intro i
    have : Φ i ≤ ∑ k, Φ k := Finset.single_le_sum (fun k _ => hΦ0 k) (Finset.mem_univ i)
    calc n ^ 2 * Φ i ≤ n ^ 2 * ∑ k, Φ k := by gcongr
      _ ≤ j := hΦ
  have hcoord : ∀ i, 1 - BC (S i) (P i) ≤ K₀ * (n ^ 2 * Φ i) := by
    intro i
    have h := hfacts i
    exact coord_bound C₁ hC₁pos (fun μ n R h1 h2 h3 h4 h5 h6 => (hC₁ μ n R h1 h2 h3 h4 h5 h6).2)
      (q i) (ℓ i) (u i) (π i) n (hq0 i) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.2 hn (le_trans (hΦi i) hj)
  -- product
  have hBCpi := BC_pi S P
  have hhd : 1 - BC (Measure.pi S) (Measure.pi P) ≤ K₀ * j := by
    rw [hBCpi]
    calc 1 - ∏ i, BC (S i) (P i) ≤ ∑ i, (1 - BC (S i) (P i)) :=
          one_sub_prod_le _ _ (fun i _ => BC_nonneg _ _) (fun i _ => BC_le_one _ _)
      _ ≤ ∑ i, K₀ * (n ^ 2 * Φ i) := Finset.sum_le_sum fun i _ => hcoord i
      _ = K₀ * (n ^ 2 * ∑ i, Φ i) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K₀ * j := by gcongr
  have hH2 : H2 (Measure.pi S) (Measure.pi P) ≤ 2 * K₀ * j := by
    rw [H2_eq]; linarith
  have htv1 : MarkovChainCLT.tvDist (Measure.pi S) (Measure.pi P) ≤
      2 * Real.sqrt (2 * K₀) * Real.sqrt j := by
    refine le_trans (tv_le_sqrt_H2 _ _) ?_
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    gcongr
  -- mean law to null
  have hr0 : ∀ i, 0 ≤ twoPointMean ℓ u π i := by
    intro i; have h := hfacts i; unfold twoPointMean
    have : 0 ≤ 1 - π i := by linarith [h.2.2.2.2.1]
    have : 0 ≤ π i := by linarith [h.2.2.2.1]
    have : 0 ≤ u i := by linarith [h.1, h.2.1, h.2.2.1]
    have : 0 ≤ ℓ i := h.1
    positivity
  have htv2 : MarkovChainCLT.tvDist (poissonExperiment n (twoPointMean ℓ u π))
      (poissonExperiment n q) ≤ Real.sqrt j := by
    refine le_trans (head_poisson_hellinger n hn.le _ _) (Real.sqrt_le_sqrt ?_)
    have := poi_eq11_hellinger_le_triangular ι (twoPointMean ℓ u π) q hr0 hq0
    calc n * ∑ i, (Real.sqrt (twoPointMean ℓ u π i) - Real.sqrt (q i)) ^ 2
        ≤ n * ∑ i, triangularCost (q i) (twoPointMean ℓ u π i) := by gcongr
      _ ≤ j := hT
  haveI : IsProbabilityMeasure (poissonExperiment n q) := by unfold poissonExperiment; infer_instance
  rw [hmix]
  calc MarkovChainCLT.tvDist (Measure.pi S) (poissonExperiment n q)
      ≤ MarkovChainCLT.tvDist (Measure.pi S) (Measure.pi P) +
        MarkovChainCLT.tvDist (Measure.pi P) (poissonExperiment n q) := tv_triangle _ _ _
    _ ≤ 2 * Real.sqrt (2 * K₀) * Real.sqrt j + Real.sqrt j := by
        rw [← hPEr]; exact add_le_add htv1 htv2
    _ = (2 * Real.sqrt (2 * K₀) + 1) * Real.sqrt j := by ring

end DEFO

theorem solution :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (q : ι → ℝ) (ε : ℝ) (ℓ u π : ι → ℝ) (n j : ℝ),
      ProbabilityVector q → PreparedLaws q ε ℓ u π → 0 < n → 0 ≤ j → j ≤ 1/128 →
      n * (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ j →
      n^2 * (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ j →
      MarkovChainCLT.tvDist (poissonMixture n (Measure.map (twoPointDraw ℓ u) (bernoulliProduct π)))
        (poissonExperiment n q) ≤ C * Real.sqrt j :=
  DEFO.obs_closeness
