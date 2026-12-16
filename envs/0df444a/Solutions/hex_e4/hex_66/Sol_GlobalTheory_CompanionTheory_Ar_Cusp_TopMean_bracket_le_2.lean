-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Cusp.TopMean.bracket_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:31:16.472728+00:00
-- url     : https://prove2.me/submissions/da8c9863-5734-48b6-8ad5-85580ef85fc9

import Mathlib
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_6f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSetStatement
import Definitions.hex_34.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLeftStatement
import Definitions.hex_da.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeRightStatement
import Definitions.hex_c7.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeMiddleStatement
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_9b.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar.Cusp.TopMean
theorem _root_.solution (f j' B : ℕ) (rd L : ℝ) (hrd : 2 ≤ rd) (hf : 1 ≤ f) (hj : 1 ≤ j')
    (hB : 2 * f * j' ≤ B) (hB64 : 64 ≤ B) :
    6 + Real.log (2 * (f : ℝ) * rd) + Real.log (2 * (f : ℝ) * j' * rd) ≤
      4 * (Real.log ((B : ℝ) * rd) + |L|) := by
  have hrd0 : (0:ℝ) < rd := by linarith
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hj' : (1:ℝ) ≤ j' := by exact_mod_cast hj
  have hB' : (2 * (f:ℝ) * j') ≤ B := by exact_mod_cast hB
  have hB64' : (64:ℝ) ≤ B := by exact_mod_cast hB64
  have a1 : Real.log (2 * (f : ℝ) * rd) ≤ Real.log ((B:ℝ) * rd) := by
    have : 2*(f:ℝ) ≤ B := by nlinarith
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right this hrd0.le)
  have a2 : Real.log (2 * (f : ℝ) * j' * rd) ≤ Real.log ((B:ℝ) * rd) := by
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hB' hrd0.le)
  have a3 : (3:ℝ) ≤ Real.log ((B:ℝ) * rd) := by
    have : Real.exp 3 ≤ (B:ℝ) * rd := by
      have := Real.exp_one_lt_d9
      have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e3]
      have h5 : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
      have h6 : (128:ℝ) ≤ B * rd := by nlinarith
      norm_num at h5; linarith
    rw [Real.le_log_iff_exp_le (by positivity)]; exact this
  have := abs_nonneg L
  linarith
