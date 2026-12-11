-- Prove2me | solution 1 for StableMatchingBounds.expected_log_candidateCount_le_C0_sub_sum_supportSizeSaving
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:26:07.089428+00:00
-- url     : https://prove2.me/submissions/a8a46157-9d6b-429e-b1a3-2d825ad53552

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_64.hex_0a.Def_StableMatchingBounds_AdditiveSavings_SupportSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_73.hex_99.Thm_StableMatchingBounds_ae_injective_revealPriority
import Theorems.hex_44.hex_49.Thm_StableMatchingBounds_average_geometricLogExpectation_eq_geometricBenchmarkC0
import Theorems.hex_17.hex_58.Thm_StableMatchingBounds_candidateCount_le_one_add_maxUnrevealedDepth
import Theorems.hex_51.hex_7e.Thm_StableMatchingBounds_expected_logOneAddDepths_le_geometricLogExpectation_sub_tailDeficits
import Theorems.hex_8a.hex_64.Thm_StableMatchingBounds_geometricLogExpectation_eq_tsum
import Theorems.hex_71.hex_b1.Thm_StableMatchingBounds_integrable_logOneAddDepths
import Theorems.hex_c4.hex_2c.Thm_StableMatchingBounds_integrable_log_candidateCount
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight
import Theorems.hex_1b.hex_d6.Thm_StableMatchingBounds_measure_maxUnrevealedDepth_ge_withFixed
import Theorems.hex_ce.hex_15.Thm_StableMatchingBounds_mul_savingDelta_le_integral_mul_pow_succ_tailDeficitWeight
import Theorems.hex_46.hex_4c.Thm_StableMatchingBounds_summable_weightedTailDeficits
import Theorems.hex_c9.hex_78.Thm_StableMatchingBounds_tailDeficitWeight_eq_tsum

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 固定した成功確率で現れる級数の各項は非負である。 -/
private theorem geometricLog_term_nonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg x))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _))
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))

/-- 幾何分布ベンチマークの級数の各項は非負である。 -/
private theorem geometricBenchmark_term_nonneg (k : ℕ) :
    0 ≤ 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
  have hk : 1 ≤ (k + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hk)) (by positivity)

/-- 幾何分布ベンチマークの級数は収束する。 -/
private theorem summable_geometricBenchmark_terms :
    Summable (fun k : ℕ =>
      2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))) := by
  have hMajor : Summable (fun k : ℕ => 4 * ((k + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have hPower := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (4 : ℝ)
  apply hMajor.of_nonneg_of_le geometricBenchmark_term_nonneg
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hj' : 1 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hLog := Real.log_le_rpow_div (x := j) hj.le (show (0 : ℝ) < 1 / 2 by norm_num)
  calc
    2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) =
        2 * Real.log j / ((j + 1) * (j + 2)) := by
      dsimp [j]
      ring_nf
    _ ≤ 2 * Real.log j / (j * j) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg hj'))
        (mul_pos hj hj) (mul_le_mul (by linarith) (by linarith) hj.le (by linarith))
    _ ≤ 4 * j ^ (1 / 2 : ℝ) / (j * j) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hj.le hj.le)
      linarith
    _ = 4 * (j ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show j * j = j ^ (2 : ℝ) by rw [Real.rpow_two, pow_two], mul_div_assoc,
        ← Real.rpow_sub hj, show (1 / 2 : ℝ) - 2 = -(3 / 2) by norm_num, Real.rpow_neg hj.le]

/-- 成功確率を固定すると、期待値の級数は収束する。 -/
private theorem summable_geometricLog_terms {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let q := 1 - x
  have hq : 0 < q := sub_pos.mpr hx.2
  have hqNorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le]
    dsimp [q]
    linarith [hx.1]
  have hPolynomial := summable_pow_mul_geometric_of_norm_lt_one 2 hqNorm
  have hShift := (summable_nat_add_iff 1).mpr hPolynomial
  have hMajor : Summable (fun k : ℕ => (k + 1 : ℝ) ^ 2 * q ^ k) := by
    apply (hShift.mul_right q⁻¹).congr
    intro k
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ q k, mul_assoc, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]
  apply hMajor.of_nonneg_of_le (geometricLog_term_nonneg hx)
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hxSquared : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hx.1.le zero_le_one)]
  have hLog : Real.log j ≤ j :=
    (Real.log_le_sub_one_of_pos hj).trans (sub_le_self _ zero_le_one)
  change j * x ^ 2 * q ^ k * Real.log j ≤ j ^ 2 * q ^ k
  calc
    j * x ^ 2 * q ^ k * Real.log j ≤ j * x ^ 2 * q ^ k * j :=
      mul_le_mul_of_nonneg_left hLog
        (mul_nonneg (mul_nonneg hj.le (sq_nonneg x)) (pow_nonneg hq.le _))
    _ ≤ j * 1 * q ^ k * j := by gcongr
    _ = j ^ 2 * q ^ k := by ring

/-- 優先度についての平均は可積分で、原稿の収束級数に等しい。 -/
private theorem geometricLogExpectation_integrable_and_average :
    Integrable geometricLogExpectation ((volume : Measure ℝ).restrict (Set.Icc 0 1)) ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))[geometricLogExpectation] =
        geometricBenchmarkC0 := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let term (k : ℕ) (x : ℝ) := (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (k : ℕ) : Continuous (term k) := by
    unfold term
    fun_prop
  have hInt (k : ℕ) : Integrable (term k) μ := (hContinuous k).integrableOn_Icc
  have hOfReal :
      (fun x => ENNReal.ofReal (geometricLogExpectation x)) =ᵐ[μ]
        (fun x => ∑' k, ENNReal.ofReal (term k x)) := by
    filter_upwards [hInside] with x hx
    rw [geometricLogExpectation_eq_tsum hx]
    exact ENNReal.ofReal_tsum_of_nonneg (geometricLog_term_nonneg hx) (summable_geometricLog_terms hx)
  have hNonneg : 0 ≤ᵐ[μ] geometricLogExpectation := by
    filter_upwards [hInside] with x hx
    change 0 ≤ geometricLogExpectation x
    rw [geometricLogExpectation_eq_tsum hx]
    exact tsum_nonneg (geometricLog_term_nonneg hx)
  have hMeasTerm (k : ℕ) : Measurable (fun x => ENNReal.ofReal (term k x)) :=
    (hContinuous k).measurable.ennreal_ofReal
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (geometricLogExpectation x)) μ :=
    (Measurable.ennreal_tsum hMeasTerm).aemeasurable.congr hOfReal.symm
  have hMeas : AEStronglyMeasurable geometricLogExpectation μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (k : ℕ) :
      (∫ x, term k x ∂μ) =
        2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
    have hFactor : term k = fun x => ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (x ^ 2 * (1 - x) ^ k) := by
      funext x
      unfold term
      ring
    rw [hFactor, integral_const_mul]
    change ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) = _
    rw [integral_geometric_weight]
    have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (geometricLogExpectation x) ∂μ) =
        ENNReal.ofReal geometricBenchmarkC0 := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum (fun k => (hMeasTerm k).aemeasurable)]
    have hCast (k : ℕ) : (∫⁻ x, ENNReal.ofReal (term k x) ∂μ) =
        ENNReal.ofReal (∫ x, term k x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt k)
        (hInside.mono fun _ hx => geometricLog_term_nonneg hx k)).symm
    simp_rw [hCast, hTermIntegral]
    unfold geometricBenchmarkC0
    exact (ENNReal.ofReal_tsum_of_nonneg geometricBenchmark_term_nonneg
      summable_geometricBenchmark_terms).symm
  refine ⟨⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · change (∫ x, geometricLogExpectation x ∂μ) = geometricBenchmarkC0
    rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg geometricBenchmark_term_nonneg)

/-- 優先度について積分する対数期待値は可積分である。 -/
private theorem integrable_geometricLogExpectation :
    Integrable geometricLogExpectation ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  geometricLogExpectation_integrable_and_average.1

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

set_option maxHeartbeats 800000 in
/-- 1座標と残りの優先度に積測度を分け、固定した座標ごとに積分する。 -/
private theorem revealPriorityMeasureWithFixed_integrable_and_integral
    {n : ℕ} {smp : SMP n} (m : smp.Man) {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
    Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f]) unitInterval ∧
      (revealPriorityMeasure smp)[f] =
        unitInterval[fun x => (revealPriorityMeasureWithFixed m x)[f]] := by
  classical
  let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure unitInterval := unitInterval_isProbabilityMeasure
  letI : Unique {v : smp.Man // v = m} :=
    { default := ⟨m, rfl⟩, uniq := fun v => Subtype.ext v.property }
  letI : Fintype {v : smp.Man // v = m} := Subtype.fintype (fun v => v = m)
  let rest := {v : smp.Man // v ≠ m} → ℝ
  let ν : Measure rest := Measure.pi fun _ : {v : smp.Man // v ≠ m} => unitInterval
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : {v : smp.Man // v ≠ m} => unitInterval))
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : smp.Man => ℝ) (fun v => v = m)
  let head := MeasurableEquiv.funUnique {v : smp.Man // v = m} ℝ
  let e : RevealPriority smp ≃ᵐ ℝ × rest :=
    split.trans (MeasurableEquiv.prodCongr head (MeasurableEquiv.refl rest))
  have hSplit (a : Measure ℝ) [IsProbabilityMeasure a] :
      MeasurePreserving e (Measure.pi fun v : smp.Man => if v = m then a else unitInterval)
        (a.prod ν) := by
    let coord (v : smp.Man) : Measure ℝ := if v = m then a else unitInterval
    letI (v : smp.Man) : IsProbabilityMeasure (coord v) := by
      unfold coord
      split <;> infer_instance
    have hPi : MeasurePreserving split (Measure.pi coord)
        ((Measure.pi fun v : {v : smp.Man // v = m} => coord v.val).prod
          (Measure.pi fun v : {v : smp.Man // v ≠ m} => coord v.val)) :=
      measurePreserving_piEquivPiSubtypeProd coord (fun v => v = m)
    have hFirst :
        (Measure.pi fun v : {v : smp.Man // v = m} => coord v.val) =
          (Measure.pi fun _ : {v : smp.Man // v = m} => a) := by
      congr 1
      funext v
      simp [coord, v.property]
    have hRest : (Measure.pi fun v : {v : smp.Man // v ≠ m} => coord v.val) = ν := by
      unfold ν
      congr 1
      funext v
      simp [coord, v.property]
    have hHead : MeasurePreserving head (Measure.pi fun _ : {v : smp.Man // v = m} => a) a :=
      measurePreserving_piUnique (fun _ : {v : smp.Man // v = m} => a)
    rw [hFirst, hRest] at hPi
    exact (hHead.prod (MeasurePreserving.id ν)).comp hPi
  have hFull : MeasurePreserving e (revealPriorityMeasure smp) (unitInterval.prod ν) := by
    simpa [revealPriorityMeasure, unitInterval] using hSplit unitInterval
  have hFixed (x : ℝ) :
      MeasurePreserving e (revealPriorityMeasureWithFixed m x) ((Measure.dirac x).prod ν) :=
    hSplit (Measure.dirac x)
  let F := f ∘ e.symm
  have hF : Integrable F (unitInterval.prod ν) :=
    ((MeasurePreserving.symm e hFull).integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hFiber (x : ℝ) : (revealPriorityMeasureWithFixed m x)[f] = ∫ y, F (x, y) ∂ν := by
    calc
      _ = ∫ z, F z ∂((Measure.dirac x).prod ν) :=
        ((MeasurePreserving.symm e (hFixed x)).integral_comp' f).symm
      _ = _ := by
        rw [Measure.dirac_prod]
        exact (MeasurableEmbedding.id.prodMk_left x).integral_map F
  change Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f]) unitInterval ∧
    (revealPriorityMeasure smp)[f] =
      unitInterval[fun x => (revealPriorityMeasureWithFixed m x)[f]]
  simp_rw [hFiber]
  refine ⟨hF.integral_prod_left, ?_⟩
  calc
    _ = ∫ z, F z ∂(unitInterval.prod ν) :=
      ((MeasurePreserving.symm e hFull).integral_comp' f).symm
    _ = _ := integral_prod F hF

/-- 固定座標ごとの期待値は、その座標の一様分布について可積分である。 -/
private theorem integrable_expected_revealPriorityMeasureWithFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man)
    {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f])
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  (revealPriorityMeasureWithFixed_integrable_and_integral m hf).1

/-- 全優先度の期待値は、1座標を固定した期待値の一様平均に等しい。 -/
private theorem integral_revealPriorityMeasure_eq_integral_withFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man)
    {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    (revealPriorityMeasure smp)[f] =
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))[fun x =>
        (revealPriorityMeasureWithFixed m x)[f]] :=
  (revealPriorityMeasureWithFixed_integrable_and_integral m hf).2

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 裾確率の不足分は非負であり、幾何分布の裾確率以下である。 -/
private theorem tailProbabilityDeficit_bounds {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailProbabilityDeficit D dir m x k ∧
      tailProbabilityDeficit D dir m x k ≤ (1 - x) ^ k := by
  unfold tailProbabilityDeficit
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ ENNReal.toReal_nonneg⟩
  have hBase : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hTail := (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx k hk).2
  rw [← ENNReal.ofReal_pow hBase] at hTail
  simpa only [ENNReal.toReal_ofReal (pow_nonneg hBase k)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail

/-- 正の深さにおける対数の増分は、零以上 `log 2` 以下である。 -/
private theorem logRatio_bounds {k : ℕ} (hk : 0 < k) (g : ℕ) :
    0 ≤ Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ∧
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ≤ Real.log 2 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hDenom : 0 < (g : ℝ) + k := by linarith
  have hLower : 1 ≤ ((g : ℝ) + k + 1) / ((g : ℝ) + k) :=
    (le_div_iff₀ hDenom).mpr (by linarith)
  have hUpper : ((g : ℝ) + k + 1) / ((g : ℝ) + k) ≤ 2 :=
    (div_le_iff₀ hDenom).mpr (by linarith)
  exact ⟨Real.log_nonneg hLower, Real.log_le_log (zero_lt_one.trans_le hLower) hUpper⟩

/-- 対数の増分は、どの確率測度に関しても可積分である。 -/
private theorem integrable_logRatio (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun g : ℕ => Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) μ := by
  have hMeas : Measurable (fun g : ℕ =>
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) := Measurable.of_discrete
  apply (integrable_const (Real.log 2)).mono' hMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (logRatio_bounds hk g).1]
    exact (logRatio_bounds hk g).2

/-- 正の深さの重みは非負であり、`log 2` 以下である。 -/
private theorem tailDeficitWeight_bounds
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailDeficitWeight x k ∧ tailDeficitWeight x k ≤ Real.log 2 := by
  rw [tailDeficitWeight, dif_pos hx]
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  refine ⟨integral_nonneg (fun g => (logRatio_bounds hk g).1), ?_⟩
  have h := integral_mono (integrable_logRatio μ hk)
    (integrable_const (Real.log 2)) (fun g => (logRatio_bounds hk g).2)
  simpa [Measure.real_def] using h

/-- support のサイズから、固定優先度のもとでの裾確率を抑える。 -/
private theorem fixedDepthTail_le_pow_of_supportSize
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k r : ℕ} (hk : 0 < k)
    (hSize : ((r + 1 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    (revealPriorityMeasureWithFixed m x
      {U | k ≤ Cone.maxUnrevealedDepth D dir U m}).toReal ≤ (1 - x) ^ r := by
  have hTail := (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx k hk).1
  have hBase : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  cases hSupport : Cone.kthSupport D dir m k with
  | none =>
    rw [hSupport] at hTail
    rw [hTail, ENNReal.toReal_zero]
    exact pow_nonneg hBase _
  | some S =>
    rw [hSupport] at hTail
    simp only [Cone.kthSupportSize, hSupport] at hSize
    rw [← (Set.toFinite S).cast_ncard_eq] at hSize
    have hSizeNat : r + 1 ≤ S.ncard := by exact_mod_cast hSize
    have hWitnesses : r ≤ (S \ {m}).ncard :=
      (Nat.le_sub_of_add_le hSizeNat).trans (Set.pred_ncard_le_ncard_diff_singleton S m)
    rw [hTail]
    change (ENNReal.ofReal (1 - x) ^ (S \ {m}).ncard).toReal ≤ (1 - x) ^ r
    rw [← ENNReal.ofReal_pow hBase, ENNReal.toReal_ofReal (pow_nonneg hBase _)]
    exact pow_le_pow_of_le_one hBase (by linarith [hx.1]) hWitnesses

/-- support のサイズが `k + 2` 以上なら、裾確率の不足分は `x * (1 - x)^k` 以上である。 -/
private theorem tailProbabilityDeficit_ge_of_supportSize_ge_add_two
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hSize : ((k + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    x * (1 - x) ^ k ≤ tailProbabilityDeficit D dir m x k := by
  have hTail := fixedDepthTail_le_pow_of_supportSize D dir m hx hk (r := k + 1) hSize
  calc
    _ = (1 - x) ^ k - (1 - x) ^ (k + 1) := by rw [pow_succ]; ring
    _ ≤ _ := sub_le_sub_left hTail _

/-- support のサイズが `k + 3` 以上なら、不足分に次の深さの項も加わる。 -/
private theorem tailProbabilityDeficit_ge_of_supportSize_ge_add_three
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hSize : ((k + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    x * (1 - x) ^ k + x * (1 - x) ^ (k + 1) ≤
      tailProbabilityDeficit D dir m x k := by
  have hTail := fixedDepthTail_le_pow_of_supportSize D dir m hx hk (r := k + 2) hSize
  calc
    _ = (1 - x) ^ k - (1 - x) ^ (k + 2) := by simp only [pow_add, pow_one, pow_two]; ring
    _ ≤ _ := sub_le_sub_left hTail _

end StableMatchingBounds

open MeasureTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 重み付き積分を項別に計算し、可積分性と積分値の級数表示を得る。 -/
private theorem integral_mul_pow_tailDeficitWeight_aux (d r : ℕ) (hd : 0 < d) :
    let coefficient (i : ℕ) :=
      2 * Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i)) /
        (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
    Summable coefficient ∧
      IntegrableOn (fun x : ℝ => x * (1 - x) ^ r * tailDeficitWeight x d) (Set.Icc 0 1) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ r * tailDeficitWeight x d) =
        ∑' i, coefficient i := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let logRatio (i : ℕ) := Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i))
  let term (i : ℕ) (x : ℝ) := x ^ 2 * (1 - x) ^ (r + i) * logRatio i
  let coefficient (i : ℕ) := 2 * logRatio i /
    (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
  let f (x : ℝ) := x * (1 - x) ^ r * tailDeficitWeight x d
  change Summable coefficient ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = ∑' i, coefficient i
  have hLog (i : ℕ) : 0 ≤ logRatio i ∧ logRatio i ≤ Real.log 2 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hj : 0 < (d : ℝ) + i := by linarith
    have hLower : 1 ≤ ((d : ℝ) + i + 1) / ((d : ℝ) + i) :=
      (le_div_iff₀ hj).mpr (by linarith)
    exact ⟨Real.log_nonneg hLower,
      Real.log_le_log (zero_lt_one.trans_le hLower) ((div_le_iff₀ hj).mpr (by linarith))⟩
  have hCoefficientNonneg (i : ℕ) : 0 ≤ coefficient i :=
    div_nonneg (mul_nonneg (by norm_num) (hLog i).1) (by positivity)
  have hCoefficient : Summable coefficient := by
    have hPower := Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    have hMajor : Summable (fun i : ℕ => (2 * Real.log 2) * ((i + 1 : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (2 * Real.log 2)
    apply hMajor.of_nonneg_of_le hCoefficientNonneg
    intro i
    rw [← div_eq_mul_inv]
    dsimp only [coefficient]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hLog i).2 (by norm_num))
      (by positivity)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [pow_two]
    calc
      (i + 1 : ℝ) * (i + 1) ≤ ((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (i : ℕ) : Continuous (term i) := by
    unfold term
    fun_prop
  have hIntegrableTerm (i : ℕ) : Integrable (term i) μ :=
    (hContinuous i).integrableOn_Icc
  have hTermNonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) : 0 ≤ term i x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) (hLog i).1
  have hSummableTerm {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      Summable (fun i => term i x) := by
    have hq : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have hq' : 1 - x < 1 := by linarith [hx.1]
    have hGeo := summable_geometric_of_lt_one hq hq'
    apply (hGeo.mul_left (x ^ 2 * (1 - x) ^ r * Real.log 2)).of_nonneg_of_le
      (hTermNonneg hx)
    intro i
    dsimp only [term]
    rw [pow_add]
    calc
      _ ≤ x ^ 2 * ((1 - x) ^ r * (1 - x) ^ i) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (hLog i).2
          (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _)))
      _ = _ := by ring
  have hExpansion {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      f x = ∑' i, term i x := by
    dsimp only [f]
    rw [tailDeficitWeight_eq_tsum hx hd, ← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [term, logRatio, pow_add, add_comm (i : ℝ) (d : ℝ)]
    ring
  have hNonneg : 0 ≤ᵐ[μ] f :=
    hInside.mono fun x hx => by rw [hExpansion hx]; exact tsum_nonneg (hTermNonneg hx)
  have hOfReal : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ]
      (fun x => ∑' i, ENNReal.ofReal (term i x)) := by
    filter_upwards [hInside] with x hx
    rw [hExpansion hx, ENNReal.ofReal_tsum_of_nonneg (hTermNonneg hx) (hSummableTerm hx)]
  have hMeasTerm (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (term i x)) μ :=
    (hContinuous i).measurable.ennreal_ofReal.aemeasurable
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (AEMeasurable.ennreal_tsum hMeasTerm).congr hOfReal.symm
  have hMeas : AEStronglyMeasurable f μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (i : ℕ) : (∫ x, term i x ∂μ) = coefficient i := by
    simp only [term, coefficient]
    rw [integral_mul_const]
    change (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ (r + i)) * logRatio i = _
    rw [integral_geometric_weight, Nat.cast_add]
    ring
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∑' i, coefficient i) := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum hMeasTerm]
    have hCast (i : ℕ) : (∫⁻ x, ENNReal.ofReal (term i x) ∂μ) =
        ENNReal.ofReal (coefficient i) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hIntegrableTerm i)
        (hInside.mono fun _ hx => hTermNonneg hx i), hTermIntegral]
    simp_rw [hCast]
    exact (ENNReal.ofReal_tsum_of_nonneg hCoefficientNonneg hCoefficient).symm
  refine ⟨hCoefficient, ⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg hCoefficientNonneg)

/-- 多項式を掛けた重みは、一様優先度の区間で可積分である。 -/
private theorem integrableOn_mul_pow_tailDeficitWeight
    (d r : ℕ) (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => x * (1 - x) ^ r * tailDeficitWeight x d)
      (Set.Icc 0 1) :=
  (integral_mul_pow_tailDeficitWeight_aux d r hd).2.1

/-- 深さ `d` の裾確率の基本改善を積分すると `savingDelta d` になる。 -/
private theorem integral_mul_pow_tailDeficitWeight_eq_savingDelta
    (d : ℕ) (hd : 0 < d) :
    (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ d * tailDeficitWeight x d) =
      savingDelta d :=
  (integral_mul_pow_tailDeficitWeight_aux d d hd).2.2

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

/-- 各組の重み付き不足分は、対応する節約量を積分で保証する可積分な下界を持つ。 -/
private theorem exists_integrand_for_supportSizeSaving
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (d : ℕ) (hd : 0 < d) :
    ∃ f : ℝ → ℝ, IntegrableOn f (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        f x ≤ tailProbabilityDeficit D dir m x d * tailDeficitWeight x d) ∧
      supportSizeSaving D dir m d ≤ ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  classical
  let base (x : ℝ) := x * (1 - x) ^ d * tailDeficitWeight x d
  let extra (x : ℝ) := x * (1 - x) ^ (d + 1) * tailDeficitWeight x d
  have hBase : IntegrableOn base (Set.Icc 0 1) :=
    integrableOn_mul_pow_tailDeficitWeight d d hd
  have hExtra : IntegrableOn extra (Set.Icc 0 1) :=
    integrableOn_mul_pow_tailDeficitWeight d (d + 1) hd
  have hBaseIntegral : (∫ x in Set.Icc (0 : ℝ) 1, base x) = savingDelta d :=
    integral_mul_pow_tailDeficitWeight_eq_savingDelta d hd
  by_cases hThree : ((d + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d
  · refine ⟨fun x => base x + extra x, Integrable.add hBase hExtra, ?_, ?_⟩
    · intro x hx
      dsimp only [base, extra]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (tailProbabilityDeficit_ge_of_supportSize_ge_add_three D dir m hx hd hThree)
        (tailDeficitWeight_bounds hx hd).1
    · rw [supportSizeSaving, if_pos hThree, integral_add hBase hExtra, hBaseIntegral,
        add_mul, one_mul]
      exact add_le_add_right (mul_savingDelta_le_integral_mul_pow_succ_tailDeficitWeight d hd) _
  · by_cases hTwo : ((d + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d
    · refine ⟨base, hBase, ?_, ?_⟩
      · intro x hx
        exact mul_le_mul_of_nonneg_right
          (tailProbabilityDeficit_ge_of_supportSize_ge_add_two D dir m hx hd hTwo)
          (tailDeficitWeight_bounds hx hd).1
      · rw [supportSizeSaving, if_neg hThree, if_pos hTwo, hBaseIntegral]
    · refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, ?_⟩
      · intro x hx
        exact mul_nonneg (tailProbabilityDeficit_bounds D dir m hx hd).1
          (tailDeficitWeight_bounds hx hd).1
      · rw [supportSizeSaving, if_neg hThree, if_neg hTwo, integral_zero]

/-- 指定した方向・深さの重み付き不足分の有限和を、全深さの級数で抑える。 -/
private theorem sum_weightedTailDeficits_le_tsum
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (pairs : Finset (OutwardDirection × ℕ)) (hDepth : ∀ p ∈ pairs, 0 < p.2)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ p ∈ pairs, tailProbabilityDeficit D p.1 m x p.2 * tailDeficitWeight x p.2) ≤
      ∑' k : ℕ, (tailProbabilityDeficit D .backward m x (k + 1) +
        tailProbabilityDeficit D .forward m x (k + 1)) * tailDeficitWeight x (k + 1) := by
  classical
  let dirs : Finset OutwardDirection := {.backward, .forward}
  let depthIndices := Finset.range (pairs.sup Prod.snd)
  let depths := depthIndices.map ⟨Nat.succ, Nat.succ_injective⟩
  let weight (dir : OutwardDirection) (d : ℕ) :=
    tailProbabilityDeficit D dir m x d * tailDeficitWeight x d
  have hWeightNonneg (dir : OutwardDirection) {d : ℕ} (hd : 0 < d) : 0 ≤ weight dir d :=
    mul_nonneg (tailProbabilityDeficit_bounds D dir m hx hd).1
      (tailDeficitWeight_bounds hx hd).1
  have hSubset : pairs ⊆ dirs.product depths := by
    rintro ⟨dir, d⟩ hp
    have hd : 0 < d := hDepth (dir, d) hp
    have hMax : d ≤ pairs.sup Prod.snd := Finset.le_sup (f := Prod.snd) hp
    apply Finset.mem_product.mpr
    refine ⟨by cases dir <;> simp [dirs], Finset.mem_map.mpr ?_⟩
    refine ⟨d - 1, Finset.mem_range.mpr ?_, ?_⟩
    · change d - 1 < pairs.sup Prod.snd
      omega
    · change d - 1 + 1 = d
      omega
  calc
    _ ≤ ∑ p ∈ dirs.product depths, weight p.1 p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSubset
      intro p hp _
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp (Finset.mem_product.mp hp).2
      have hd : k + 1 = p.2 := hk
      exact hWeightNonneg p.1 (hd ▸ Nat.zero_lt_succ k)
    _ = ∑ k ∈ depthIndices, (weight .backward (k + 1) + weight .forward (k + 1)) := by
      calc
        _ = ∑ dir ∈ dirs, ∑ d ∈ depths, weight dir d :=
          Finset.sum_product dirs depths (fun p => weight p.1 p.2)
        _ = _ := by simp [dirs, depths, Finset.sum_add_distrib, Nat.succ_eq_add_one]
    _ ≤ _ := by
      simp only [weight, ← add_mul]
      exact (summable_weightedTailDeficits D m x hx).sum_le_tsum depthIndices
        (fun k _ => by
          rw [add_mul]
          exact add_nonneg (hWeightNonneg .backward (Nat.zero_lt_succ k))
            (hWeightNonneg .forward (Nat.zero_lt_succ k)))

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (pairs : Finset (OutwardDirection × ℕ))
    (hDepth : ∀ p ∈ pairs, 0 < p.2) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤
      geometricBenchmarkC0 -
        ∑ p ∈ pairs, supportSizeSaving D p.1 m p.2 := by
  let μ := revealPriorityMeasure smp
  let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let score (U : RevealPriority smp) := Cone.logOneAddDepths D U U m
  let f (p : OutwardDirection × ℕ) : ℝ → ℝ :=
    if hp : 0 < p.2 then
      Classical.choose (exists_integrand_for_supportSizeSaving D p.1 m p.2 hp)
    else fun _ => 0
  let savings (x : ℝ) := ∑ p ∈ pairs, f p x
  have hf (p : OutwardDirection × ℕ) (hp : p ∈ pairs) :
      Integrable (f p) unitInterval ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1,
          f p x ≤ tailProbabilityDeficit D p.1 m x p.2 * tailDeficitWeight x p.2) ∧
        supportSizeSaving D p.1 m p.2 ≤ ∫ x, f p x ∂unitInterval := by
    dsimp only [f]
    rw [dif_pos (hDepth p hp)]
    exact Classical.choose_spec (exists_integrand_for_supportSizeSaving D p.1 m p.2 (hDepth p hp))
  have hSavings : Integrable savings unitInterval :=
    integrable_finset_sum pairs (fun p hp => (hf p hp).1)
  have hSavingsIntegral :
      (∑ p ∈ pairs, supportSizeSaving D p.1 m p.2) ≤ ∫ x, savings x ∂unitInterval := by
    dsimp only [savings]
    rw [integral_finset_sum pairs (fun p hp => (hf p hp).1)]
    exact Finset.sum_le_sum (fun p hp => (hf p hp).2.2)
  have hScore : Integrable score μ :=
    integrable_logOneAddDepths μ D m measurable_id measurable_id
  have hInside : ∀ᵐ x ∂unitInterval, x ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold unitInterval
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hFixed : (fun x => (revealPriorityMeasureWithFixed m x)[score])
      ≤ᶠ[ae unitInterval] fun x => geometricLogExpectation x - savings x := by
    change ∀ᵐ x ∂unitInterval,
      (revealPriorityMeasureWithFixed m x)[score] ≤ geometricLogExpectation x - savings x
    filter_upwards [hInside] with x hx
    have hSavingsBound :=
      (Finset.sum_le_sum fun p hp => (hf p hp).2.1 x hx).trans
        (sum_weightedTailDeficits_le_tsum D m pairs hDepth x hx)
    exact (expected_logOneAddDepths_le_geometricLogExpectation_sub_tailDeficits D m x hx).trans
      (sub_le_sub_left hSavingsBound _)
  have hCandidate :
      (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ)) ≤ᶠ[ae μ] score := by
    change ∀ᵐ U ∂μ, Real.log (candidateCount D U m : ℝ) ≤ score U
    filter_upwards [ae_injective_revealPriority smp] with U hU
    apply Real.log_le_log (by exact_mod_cast candidateCount_pos D U m)
    change (candidateCount D U m : ℝ) ≤
      1 + (Cone.maxUnrevealedDepth D .backward U m : ℝ) +
        (Cone.maxUnrevealedDepth D .forward U m : ℝ)
    exact_mod_cast candidateCount_le_one_add_maxUnrevealedDepth D U m hU
  calc
    _ ≤ μ[score] :=
      integral_mono_ae (g := score) (integrable_log_candidateCount D m) hScore hCandidate
    _ = ∫ x, (revealPriorityMeasureWithFixed m x)[score] ∂unitInterval :=
      integral_revealPriorityMeasure_eq_integral_withFixed m hScore
    _ ≤ ∫ x, geometricLogExpectation x - savings x ∂unitInterval :=
      integral_mono_ae (g := fun x => geometricLogExpectation x - savings x)
        (integrable_expected_revealPriorityMeasureWithFixed m hScore)
        (integrable_geometricLogExpectation.sub hSavings) hFixed
    _ = geometricBenchmarkC0 - ∫ x, savings x ∂unitInterval := by
      rw [integral_sub integrable_geometricLogExpectation hSavings,
        average_geometricLogExpectation_eq_geometricBenchmarkC0]
    _ ≤ _ := sub_le_sub_left hSavingsIntegral _
