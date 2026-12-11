-- Prove2me | solution 1 for StableMatchingBounds.mul_savingDelta_le_integral_mul_pow_succ_tailDeficitWeight
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:25:06.897219+00:00
-- url     : https://prove2.me/submissions/31eaade5-c2bc-43f8-bbc1-c1730c12ff4d

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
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
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight
import Theorems.hex_c9.hex_78.Thm_StableMatchingBounds_tailDeficitWeight_eq_tsum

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

end StableMatchingBounds

open MeasureTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution
    (d : ℕ) (hd : 0 < d) :
    ((d + 1 : ℝ) / (d + 4 : ℝ)) * savingDelta d ≤
      ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ (d + 1) * tailDeficitWeight x d := by
  obtain ⟨hBase, _, _⟩ := integral_mul_pow_tailDeficitWeight_aux d d hd
  obtain ⟨hShift, _, hIntegral⟩ := integral_mul_pow_tailDeficitWeight_aux d (d + 1) hd
  rw [hIntegral, savingDelta, ← tsum_mul_left]
  apply (hBase.mul_left _).tsum_le_tsum _ hShift
  intro i
  let j : ℝ := (d : ℝ) + i
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj : 0 < j := by dsimp [j]; linarith
  have hRatio : ((d + 1 : ℝ) / (d + 4 : ℝ)) ≤ (j + 1) / (j + 4) := by
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    dsimp [j]
    nlinarith
  have hLog : 0 ≤ Real.log ((j + 1) / j) :=
    Real.log_nonneg ((le_div_iff₀ hj).mpr (by linarith))
  change _ ≤ 2 * Real.log ((j + 1) / j) /
    ((((d + 1 : ℕ) : ℝ) + i + 1) * (((d + 1 : ℕ) : ℝ) + i + 2) *
      (((d + 1 : ℕ) : ℝ) + i + 3))
  calc
    _ ≤ ((j + 1) / (j + 4)) *
          (2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))) :=
      mul_le_mul_of_nonneg_right hRatio (div_nonneg (by positivity) (by positivity))
    _ = _ := by
      have h1 : 0 < j + 1 := by linarith
      have h2 : 0 < j + 2 := by linarith
      have h3 : 0 < j + 3 := by linarith
      have h4 : 0 < j + 4 := by linarith
      rw [Nat.cast_add, Nat.cast_one]
      rw [show (d : ℝ) + 1 + i + 1 = j + 2 by dsimp [j]; ring,
        show (d : ℝ) + 1 + i + 2 = j + 3 by dsimp [j]; ring,
        show (d : ℝ) + 1 + i + 3 = j + 4 by dsimp [j]; ring]
      field_simp
