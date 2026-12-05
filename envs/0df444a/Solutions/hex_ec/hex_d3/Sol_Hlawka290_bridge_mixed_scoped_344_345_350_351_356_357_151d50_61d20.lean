-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_344_345_350_351_356_357_151d50_61d20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:37:31.628898+00:00
-- url     : https://prove2.me/submissions/397746d3-1c95-4a95-b1e7-a09e8f5eeb25

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem lpNorm_lower_exponent_bound_three {r p : ℝ} (hr : 0<r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm r v≤(3:ℝ)^(1/r-1/p)*lpNorm p v := by
  have hp := hr.trans_le hrp
  have hRatio : 1≤p/r := (le_div_iff₀ hr).mpr (by simpa using hrp)
  have hProduct : r*(p/r)=p := by field_simp
  have hS := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i ↦ ‖v i‖^r) hRatio
    (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Real.rpow_mul (norm_nonneg _),hProduct] at hS
  rw [←lpNorm_rpow hr,←lpNorm_rpow hp,←Real.rpow_mul (lpNorm_nonneg r v),hProduct] at hS
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg r v) _) hS
    (show 0≤1/p by positivity)
  have inverse : p*(1/p)=1 := by field_simp
  have loss : (p/r-1)*(1/p)=1/r-1/p := by field_simp
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg p v) _),
    ←Real.rpow_mul (lpNorm_nonneg r v),
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (show (0:ℝ)≤3 by norm_num),
    inverse,loss,Real.rpow_one,Real.rpow_one] at hRoot

theorem lpNorm_decreases_exponent_three {r p : ℝ} (hr : 1≤r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm p v≤lpNorm r v := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp := hr₀.trans_le hrp
  by_cases zero : v=0
  · rw [zero,lpNorm_zero hp,lpNorm_zero hr₀]
  have hN := lpNorm_pos hr₀ zero
  have hBound (j : Fin 3) : ‖v j‖/lpNorm r v≤1 := (div_le_one hN).mpr (norm_apply_le_lpNorm hr v j)
  have mass : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^r)=1 := by
    simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hr₀]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have bound : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^p)≤1 :=
    (Finset.sum_le_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hN.le) (hBound j) hr₀.le hrp)).trans_eq mass
  simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hp] at bound
  have powers := (div_le_one (Real.rpow_pos_of_pos hN p)).mp bound
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p v) hN.le hp).mp powers

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem ordinary_pair_projection {r p b loss : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℝ)
    (growth : ∀ i, coefficient i * lpNorm p (P i) ≤ lpNorm r (P i)) :
    ∑ i, coefficient i * lpNorm p (P i) ≤ loss *
      (lpNorm p (pairOrbitRow P 0) + lpNorm p (pairOrbitRow P 1) +
        lpNorm p (pairOrbitRow P 2) + lpNorm p (pairOrbitTotal P)) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : 0 < p := hr₀.trans_le hrp
  have loss_exponent : 1 / r - 1 / p ≤ 1 / r - 1 / b :=
    sub_le_sub_left (one_div_le_one_div_of_le hp hpb) _
  have factor := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    loss_exponent).trans loss_bound
  have bound (v : Fin 3 → ℝ) : lpNorm r v ≤ loss * lpNorm p v :=
    (lpNorm_lower_exponent_bound_three hr₀ hrp v).trans
      (mul_le_mul_of_nonneg_right factor (lpNorm_nonneg p v))
  have ordinary_bound := ordinary (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)
  have deficit : 0 ≤ hlawkaDeficit r 1 (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) := by
    unfold hlawkaDeficit
    simp only [tripleGap, pairGapSum, pairGap] at ordinary_bound
    linarith only [ordinary_bound]
  rw [pair_orbit_cost_eq_deficit] at deficit
  simp only [pairOrbitCost] at deficit
  have mass : ∑ i, coefficient i * lpNorm p (P i) ≤ pairOrbitMass r P :=
    Finset.sum_le_sum (fun i _ ↦ growth i)
  simp only [pairOrbitMass, Fin.sum_univ_three] at mass ⊢
  simp only [mul_add]
  linarith only [mass, deficit, bound (pairOrbitRow P 0), bound (pairOrbitRow P 1),
    bound (pairOrbitRow P 2), bound (pairOrbitTotal P)]

end HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def ordinaryPairProjectionRow (coefficient : Fin 3 → ℚ) (loss : ℚ) : Row 16 :=
  asRow ((fun t ↦ coefficient 0 * pairNormForm 0 t) +
    (fun t ↦ coefficient 1 * pairNormForm 1 t) + (fun t ↦ coefficient 2 * pairNormForm 2 t) -
    (fun t ↦ loss * (rowForm 0 + rowForm 1 + rowForm 2 + totalNormForm) t))

theorem ordinaryPairProjectionRow.sound {r p b : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℚ) (loss : ℚ)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (growth : ∀ i, (coefficient i : ℝ) * lpNorm p (P i) ≤ lpNorm r (P i)) :
    (ordinaryPairProjectionRow coefficient loss).eval (chartPoint p (pairOrbitRow P)) ≤
      (ordinaryPairProjectionRow coefficient loss).bound := by
  have projection := ordinary_pair_projection hr hrp hpb ordinary loss_bound P
    (fun i ↦ (coefficient i : ℝ)) growth
  rw [Fin.sum_univ_three] at projection
  simp only [ordinaryPairProjectionRow, asRow_eval, asRow_bound, dot_sub, dot_add, dot_mul_const,
    dot_pairNorm, dot_row, dot_totalNorm, pairOrbit_pair_eq, pairOrbit_total_eq, Rat.cast_zero]
  exact sub_nonpos.mpr projection

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay88_anchorFacts :
    (22001/20000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    scalarEnvelope (151/50 : ℝ) (416757/500000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/(151/50 : ℝ))≤1 := by
  let v0 : ℝ := (151/50 : ℝ)
  have h0 : (⟨(151/50:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (151/50:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86937/100000 : ℝ)
  have h8 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v10 : ℝ := (13063/100000 : ℝ)
  have h10 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v12 : ℝ := (113063/100000 : ℝ)
  have h12 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (416757/500000 : ℝ)
  have h16 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(3276182197691/5000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(21401767367/10000000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(81116758383201/10000000000000:ℚ), (20279189595801/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(5769749448919/10000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(13276182197691/5000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(21401767367/5000000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16231912383587/2000000000000:ℚ), (10144945239743/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(15769749448919/10000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7884874724459/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2763513043147/2000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13276182197691/5000000000000:ℚ) (13817565215735,13817565215738)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13817565215735,13817565215738)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(80013975761/40000000000:ℚ), (10001746970127/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16231912383587/2000000000000:ℚ) (20003493940250,20003493940253)) (right:=powerIntervalFromScaled (10144945239743/1250000000000:ℚ) (20003493940251,20003493940254)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9243279636481/10000000000000:ℚ), (1848655927297/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7884874724459/10000000000000:ℚ) (9243279636481,9243279636484)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9243279636485)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14476858714201/10000000000000:ℚ), (452401834819/312500000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14387560751037/10000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(2033375976493/1250000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2711167968657/5000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3924234011313/10000000000000:ℚ), (3924234011317/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(172598165181/312500000000:ℚ), (5523141285799/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(151344072703/2000000000000:ℚ), (756720363519/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6075765988683/10000000000000:ℚ), (6075765988687/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1100056231461/1000000000000:ℚ), (1375070289329/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(151344072703/1000000000000:ℚ), (756720363519/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(1375062110343/1250000000000:ℚ), (11000496882803/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1100056231461/1000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11000496882803/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(44961127347/31250000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86937/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using ((by norm_num : (22001/20000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11000496882803/10000000000000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86937/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) := by
  have hpI : (⟨(151/50:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86937/100000 : ℝ)
  have h6 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v8 : ℝ := (13063/100000 : ℝ)
  have h8 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v10 : ℝ := (113063/100000 : ℝ)
  have h10 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/303:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (416757/500000 : ℝ)
  have h14 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (50/151 : ℝ)
  have h18 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50/151:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/45753:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(6543198389003/10000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(2621320243/1250000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(81116758383201/10000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(2879626010211/5000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(26543198389003/10000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(2621320243/625000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(81158699507089/10000000000000:ℚ), (81723773591317/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7879626010211/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6900627263983/5000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26543198389003/10000000000000:ℚ) (13801254527966,13815985599166)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13802827252304,13817565215738)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19957704462021/10000000000000:ℚ), (400988685783/200000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81158699507089/10000000000000:ℚ) (19957704462021,20003423556086)) (right:=powerIntervalFromScaled (81723773591317/10000000000000:ℚ) (20003458357562,20049434289150)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1848248355629/2000000000000:ℚ), (902898477/976562500:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7879626010211/10000000000000:ℚ) (9241241778145,9243648743460)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9245680404480)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14443720113069/10000000000000:ℚ), (14527254930719/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(7185148774113/5000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(324949790339/200000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5415829838983/10000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(391952544057/1000000000000:ℚ), (3928871774903/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(5472745069281/10000000000000:ℚ), (5556279886931/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(73664023/976562500:ℚ), (151751644371/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1399864675791/10000000000000:ℚ), (-139986467579/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86937, 50000, -1⟩ ⟨86937, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-458621173001/5000000000000:ℚ), (-183191845829/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2779244308387/10000000000000:ℚ), (-2766196872017/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1047064587943/10000000000000:ℚ), (-1041789285061/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9761884406687/10000000000000:ℚ), (976533705169/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨26543198389003, 20000000000000, 1⟩ ⟨5310472879077, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10812401639633/10000000000000:ℚ), (-2700918422937/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-20353863794837/10000000000000:ℚ), (-5088465948709/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13063, 12500, -3⟩ ⟨13063, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-21780432901/5000000000000:ℚ), (-853663923/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-21780432901/2500000000000:ℚ), (-853663923/100000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(28112926184737/5000000000000:ℚ), (56616934100123/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(5613873063787/1000000000000:ℚ), (56531567707823/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(169538966526367/10000000000000:ℚ), (10705665634669/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10372683435679/5000000000000:ℚ), (5276410637277/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(20938213980191/10000000000000:ℚ), (4201519705947/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨81158699507089, 80000000000000, 3⟩ ⟨81723773591317, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-262231658377/10000000000000:ℚ), (167428568917/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(21715155881/1250000000000:ℚ), (91224597467/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(68090484737/10000000000000:ℚ), (71681949233/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(1863209323/500000000000:ℚ), (19914248639/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6071128225097/10000000000000:ℚ), (608047455943/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753793537077/2000000000000:ℚ), (441663020123/500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10541442033371/10000000000000:ℚ), (219596604171/200000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4621878227399/5000000000000:ℚ), (2424692485173/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4640510320629/5000000000000:ℚ), (973859843797/1000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2995093859333/10000000000000:ℚ), (192951538637/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30062667246717/10000000000000:ℚ), (8128792364573/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1821047802917/10000000000000:ℚ), (-455261950729/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨416757, 250000, -1⟩ ⟨416757, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-210139791147/2000000000000:ℚ), (-524393661911/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(101/50:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1727401105567/2500000000000:ℚ), (216318706439/312500000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2020157956579/10000000000000:ℚ), (-15691324711/78125000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2383046508837/10000000000000:ℚ), (-2376387605351/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7879626010211, 5000000000000, -1⟩ ⟨7884874724461, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(89057412193/2500000000000:ℚ), (374556945829/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(384634344669/2500000000000:ℚ), (1539276347821/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(28449902609/5000000000000:ℚ), (14392850981/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(28449902609/2500000000000:ℚ), (14392850981/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(4759938030549/10000000000000:ℚ), (633291543597/1250000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (416757/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14527254930719/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(902898477/976562500 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30062667246717/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(633291543597/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(416757/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14527254930719/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (902898477/976562500 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (633291543597/1250000000000 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary151d50To303d100 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    1<affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p ∧ affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (151/50 : ℝ) (303/100 : ℝ),
      0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86937/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86937/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86937/100000 : ℝ) := by
    intro x hx
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(151/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))).trans localReplay88_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP303D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234115639330, 10234115639333), (10470012347523, 10470012347526), (10707676379942, 10707676379945),
  (10947094302356, 10947094302359), (11188252979456, 11188252979459), (11431139563951, 11431139563954), (11675741486211, 11675741486214),
  (11922046444427, 11922046444430), (12170042395250, 12170042395253), (12419717544884, 12419717544887), (12671060340599, 12671060340602),
  (12924059462646, 12924059462649), (13178703816542, 13178703816545), (13434982525712, 13434982525715), (13692884924459, 13692884924462),
  (13952400551254, 13952400551257), (14213519142309, 14213519142312), (14476230625443, 14476230625446), (14740525114203, 14740525114206),
  (15006392902232, 15006392902235), (15273824457884, 15273824457887), (15542810419047, 15542810419050), (15813341588191, 15813341588194),
  (16085408927609, 16085408927612), (16359003554850, 16359003554853), (16634116738332, 16634116738335), (16910739893125, 16910739893128),
  (17188864576905, 17188864576908), (17468482486049, 17468482486052), (17749585451891, 17749585451894), (18032165437109, 18032165437112),
  (18316214532251, 18316214532254), (18601724952385, 18601724952388), (18888689033873, 18888689033876), (19177099231258, 19177099231261),
  (19466948114265, 19466948114268), (19758228364904, 19758228364907), (20050932774676, 20050932774679), (20345054241875, 20345054241878),
  (20640585768982, 20640585768985), (20937520460147, 20937520460150), (21235851518753, 21235851518756), (21535572245067, 21535572245070),
  (21836676033961, 21836676033964), (22139156372713, 22139156372716), (22443006838875, 22443006838878), (22748221098209, 22748221098212),
  (23054792902692, 23054792902695), (23362716088583, 23362716088586), (23671984574543, 23671984574546), (23982592359826, 23982592359829),
  (24294533522512, 24294533522515), (24607802217801, 24607802217804), (24922392676360, 24922392676363), (25238299202709, 25238299202712),
  (25555516173669, 25555516173672), (25874038036845, 25874038036848), (26193859309154, 26193859309157), (26514974575400, 26514974575403),
  (26837378486888, 26837378486891), (27161065760074, 27161065760077), (27486031175257, 27486031175260), (27812269575307, 27812269575310),
  (28139775864425, 28139775864428)
]

def supportGrid310SharedP303D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP303D100N64[i.val]!⟩

theorem supportGridValid310SharedP303D100N64 : supportGrid310SharedP303D100N64.Valid (303/203:ℚ) (303/203:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[440468265186075524411662776996739321810035529605498749944123803974525326638615491164182274845829094578725702342112220765257729898953386605927808771123187433329476530497870183449477148685643788364894527658136747518629123026431892458419809100859245745976727310047393870275959541399789541273553960539915960496345524452113803753229065634660999792411507387061623284943259309804379579333595609737603475760418236374109052,
  36981798264403994102361946]

private def localReplay425_model : ClippedChartReplay 64 17 4 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(485384702797/500000000000:ℚ),(171187963357/1250000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay425_tree : ClippedChartTree 17 4 1 :=
  .split 1 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3124069080482962307692936278973339041387050897095095684224336818657728359629750998398191135688901694079881219664896623377529914884288495656442122769008120909344426970912262322353399995848582291938401753069622734825152408191588091901476507476824194 (-71964006521162917839/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095766667175672816445376260009595815808463237667556602726449408078720506998776859390047737505511057195458491779527358654874269676154760264092653119292523689590759530508468413031500841086279193243119363028037682457119281643263822485310531159228546 (-356560240751885517/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3030410227899526388636840229809737606721026211578453677688799420314866825451671057159041177244151981260443538389726229621529557127602535228781306252362123991194486523149046112218476564130956120126928986264799133406412306369568799834933144377532546 (-43629088660916109/12500000000000000:ℚ) true))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (151/50:ℚ) := by
  decide +kernel

private theorem localReplay425_support_checked : ∀ j,((localReplay425_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 17,((localReplay425_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed344Ordinary151d50To303d100Support16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay425_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay425_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay425_model,asRow,Row.eval]
    simp
  exact localReplay425_tree.sound ⟨hCore,localReplay425_cap_checked,bank⟩ ranges localReplay425_tree_checked

theorem exclude300Mixed344Ordinary151d50To303d100 {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (344:Fin 409)).1 (representativePattern (344:Fin 409)).2) : False := by
  rw [show representativePattern (344:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed344Ordinary151d50To303d100Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
    (110347/100000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    scalarEnvelope (303/100 : ℝ) (829489/1000000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/(303/100 : ℝ))≤1 := by
  let v0 : ℝ := (303/100 : ℝ)
  have h0 : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (303/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86651/100000 : ℝ)
  have h8 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v10 : ℝ := (13349/100000 : ℝ)
  have h10 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v12 : ℝ := (113349/100000 : ℝ)
  have h12 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (829489/1000000 : ℝ)
  have h16 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6478193926573/10000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(11196432481/5000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(1418849139177/2500000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26478193926573/10000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(11196432481/2500000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(40862877893249/5000000000000:ℚ), (81725755786507/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(3918849139177/2500000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(3918849139177/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13790090459787/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26478193926573/10000000000000:ℚ) (13790090459787,13790090459790)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13790090459788,13790090459791)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5000904620437/2500000000000:ℚ), (2500452310219/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40862877893249/5000000000000:ℚ) (20003618481748,20003618481751)) (right:=powerIntervalFromScaled (81725755786507/10000000000000:ℚ) (20003618481749,20003618481752)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(1845477361181/2000000000000:ℚ), (9227386805909/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3918849139177/5000000000000:ℚ) (9227386805905,9227386805908)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9227386805909)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14505792068641/10000000000000:ℚ), (14505792068649/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(8144294283969/5000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2714764761323/5000000000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3937268967507/10000000000000:ℚ), (3937268967511/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5494207931351/10000000000000:ℚ), (5494207931359/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(772613194091/10000000000000:ℚ), (154522638819/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6062731032489/10000000000000:ℚ), (6062731032493/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5517384041733/5000000000000:ℚ), (11034768083491/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(772613194091/5000000000000:ℚ), (154522638819/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11034693770647/10000000000000:ℚ), (2206938754141/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5517384041733/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2206938754141/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14370297548229/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86651/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using ((by norm_num : (110347/100000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2206938754141/2000000000000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86651/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) := by
  have hpI : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86651/100000 : ℝ)
  have h6 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v8 : ℝ := (13349/100000 : ℝ)
  have h8 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v10 : ℝ := (113349/100000 : ℝ)
  have h10 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(25/76:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (829489/1000000 : ℝ)
  have h14 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/303 : ℝ)
  have h18 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/303:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23028:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3234459255671/5000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(21946443357/10000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(40840485028287/5000000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(1132959314673/2000000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13234459255671/5000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(21946443357/5000000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(10215607867911/1250000000000:ℚ), (82293891862417/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(3132959314673/2000000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(3916199143341/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13773932789901/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13234459255671/5000000000000:ℚ) (13773932789901,13788495974715)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13775520351128,13790090459791)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(4989494200143/2500000000000:ℚ), (5012351595609/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10215607867911/1250000000000:ℚ) (19957976800572,20003546357091)) (right:=powerIntervalFromScaled (82293891862417/10000000000000:ℚ) (20003581669872,20049406382436)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9225327024433/10000000000000:ℚ), (9229827809083/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3916199143341/5000000000000:ℚ) (9225327024433,9227774259353)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9229827809083)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7236347309963/5000000000000:ℚ), (7278025342601/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14353168428809/10000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1626917288237/1000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(84735275429/156250000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(786515163663/2000000000000:ℚ), (788377525209/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2721974657399/5000000000000:ℚ), (2763652690037/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(770172190917/10000000000000:ℚ), (774672975567/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-716408146061/5000000000000:ℚ), (-1432816292121/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86651, 50000, -1⟩ ⟨86651, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-928206180153/10000000000000:ℚ), (-185375436709/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1410873393833/5000000000000:ℚ), (-2808437866141/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-21321209527/200000000000:ℚ), (-106066066059/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9733860652641/10000000000000:ℚ), (973736430559/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13234459255671, 10000000000000, 1⟩ ⟨1654887120411, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-540171239097/500000000000:ℚ), (-10794521313231/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4027457420629/2000000000000:ℚ), (-2517160887893/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13349, 12500, -3⟩ ⟨13349, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-45093155087/10000000000000:ℚ), (-44194183077/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-45093155087/5000000000000:ℚ), (-44194183077/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(56616934100111/10000000000000:ℚ), (28505368009657/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56526747789937/10000000000000:ℚ), (1423058691329/250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(171276045803509/10000000000000:ℚ), (173043936865607/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20812728858401/10000000000000:ℚ), (2117396476831/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2625966478209/1250000000000:ℚ), (21077117939811/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨10215607867911, 10000000000000, 3⟩ ⟨82293891862417, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-26438908141/1000000000000:ℚ), (83116471319/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(182698104741/10000000000000:ℚ), (191601573451/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(574779319/80000000000:ℚ), (4720449197/625000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(39113368497/10000000000000:ℚ), (41746182789/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1211622474791/2000000000000:ℚ), (1213484836337/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(547982564759/625000000000:ℚ), (8831773391723/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10530132231821/10000000000000:ℚ), (5484828862289/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(9232526188231/10000000000000:ℚ), (1211019140103/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1158954944591/1250000000000:ℚ), (9729899303613/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(23153581361/78125000000:ℚ), (152755523823/500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15173984096757/5000000000000:ℚ), (32830704297659/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-934727152201/5000000000000:ℚ), (-1869454304401/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨829489, 500000, -1⟩ ⟨829489, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-530494726107/5000000000000:ℚ), (-1059007833763/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6829260633191/10000000000000:ℚ), (3421019782487/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(3916199143341/2500000000000:ℚ), (1959424569589/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-1029508401091/5000000000000:ℚ), (-20470255567/100000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-1221581676473/5000000000000:ℚ), (-609099721703/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨3916199143341, 2500000000000, -1⟩ ⟨1959424569589, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(37738208463/1000000000000:ℚ), (198068898123/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(1573019736263/10000000000000:ℚ), (314757433911/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(29658260183/5000000000000:ℚ), (15002955477/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(29658260183/2500000000000:ℚ), (15002955477/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(989187543981/2000000000000:ℚ), (5255168183023/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (829489/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7278025342601/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9229827809083/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15173984096757/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5255168183023/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(829489/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7278025342601/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9229827809083/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5255168183023/10000000000000 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary303d100To76d25 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    1<affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p ∧ affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (303/100 : ℝ) (76/25 : ℝ),
      0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86651/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86651/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86651/100000 : ℝ) := by
    intro x hx
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(303/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))).trans localReplay426_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP76D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10233732492735, 10233732492738), (10469234390225, 10469234390228), (10706491973108, 10706491973111),
  (10945491832356, 10945491832359), (11186220857770, 11186220857773), (11428666227073, 11428666227076), (11672815395551, 11672815395554),
  (11918656086201, 11918656086204), (12166176280369, 12166176280372), (12415364208838, 12415364208841), (12666208343334, 12666208343337),
  (12918697388440, 12918697388443), (13172820273877, 13172820273880), (13428566147146, 13428566147149), (13685924366490, 13685924366493),
  (13944884494185, 13944884494188), (14205436290115, 14205436290118), (14467569705627, 14467569705630), (14731274877659, 14731274877662),
  (14996542123106, 14996542123109), (15263361933427, 15263361933430), (15531724969479, 15531724969482), (15801622056553, 15801622056556),
  (16073044179621, 16073044179624), (16345982478767, 16345982478770), (16620428244801, 16620428244804), (16896372915043, 16896372915046),
  (17173808069270, 17173808069273), (17452725425824, 17452725425827), (17733116837854, 17733116837857), (18014974289715, 18014974289718),
  (18298289893488, 18298289893491), (18583055885632, 18583055885635), (18869264623759, 18869264623762), (19156908583523, 19156908583526),
  (19445980355619, 19445980355622), (19736472642889, 19736472642892), (20028378257528, 20028378257531), (20321690118386, 20321690118389),
  (20616401248362, 20616401248365), (20912504771892, 20912504771895), (21209993912510, 21209993912513), (21508861990497, 21508861990500),
  (21809102420611, 21809102420614), (22110708709880, 22110708709883), (22413674455477, 22413674455480), (22717993342658, 22717993342661),
  (23023659142762, 23023659142765), (23330665711284, 23330665711287), (23639006985995, 23639006985998), (23948676985131, 23948676985134),
  (24259669805633, 24259669805636), (24571979621438, 24571979621441), (24885600681825, 24885600681828), (25200527309809, 25200527309812),
  (25516753900584, 25516753900587), (25834274920007, 25834274920010), (26153084903132, 26153084903135), (26473178452784, 26473178452787),
  (26794550238169, 26794550238172), (27117194993534, 27117194993537), (27441107516853, 27441107516856), (27766282668557, 27766282668560),
  (28092715370299, 28092715370302)
]

def supportGrid310SharedP76D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP76D25N64[i.val]!⟩

theorem supportGridValid310SharedP76D25N64 : supportGrid310SharedP76D25N64.Valid (76/51:ℚ) (76/51:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[123351325715087197771461803102231097754624296679477973354676046471658545761678801514577449316894591049801971502682230054809518927073043939889347886979622297875377763578769130109802303630692050298572999817976407036434872634680922307324125879954116904400575353904903048658065431141623825638161460235042887614330248103585418420577488020279451213430795728007525320113027332329877052866191569537701290804073615837456929,
  2879936750565526521493534037367812771808763197603271]

private def localReplay428_model : ClippedChartReplay 64 18 4 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 18 4 1 :=
  .split 1 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3141370389994049962681309618346595146808930073123258953853550911712290030586273429454124617847821657066119710731830090089434530935793962864295587345350863667674316470690154233193451471178164102483122696453180553815271816859321899405199863518449794 (-56533240725807820617/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3112339131452928743507541546887299215763898995710474505377609059364257498715401307307064079495615770217345156024518590372770425905790541155571231863918233747597121854213270498057108612729693921039679539803325771230514978761592749404794888039641218 (-224043134730483693/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3044638546493517155182576501887291315960168069559752829206991965873167826460731824701424349695632175733446418432363277665376585816712250312504870225527419840354770332310860072836303842762327576689328030020052623762364951414462999645743748029350018 (-1753357439889877473/500000000000000000:ℚ) true))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 18,((localReplay428_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed344Ordinary303d100To76d25Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed344Ordinary303d100To76d25 {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (344:Fin 409)).1 (representativePattern (344:Fin 409)).2) : False := by
  rw [show representativePattern (344:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed344Ordinary303d100To76d25Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay429_anchorFacts :
    (11069/10000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    scalarEnvelope (76/25 : ℝ) (103191/125000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/(76/25 : ℝ))≤1 := by
  let v0 : ℝ := (76/25 : ℝ)
  have h0 : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21593/25000 : ℝ)
  have h8 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v10 : ℝ := (3407/25000 : ℝ)
  have h10 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v12 : ℝ := (28407/25000 : ℝ)
  have h12 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (103191/125000 : ℝ)
  have h16 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(1601451741141/2500000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(23370804347/10000000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2791481159367/5000000000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(6601451741141/2500000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(23370804347/5000000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(41147923870589/5000000000000:ℚ), (82295847741187/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7791481159367/5000000000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7791481159367/10000000000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2752624164293/2000000000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6601451741141/2500000000000:ℚ) (13763120821465,13763120821468)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13763120821466,13763120821469)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(2500467257307/1250000000000:ℚ), (20003738058459/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147923870589/5000000000000:ℚ) (20003738058456,20003738058459)) (right:=powerIntervalFromScaled (82295847741187/10000000000000:ℚ) (20003738058456,20003738058459)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4605944459177/5000000000000:ℚ), (4605944459179/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7791481159367/10000000000000:ℚ) (9211888918354,9211888918357)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9211888918358)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7267151948289/5000000000000:ℚ), (7267151948293/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16309218222287/10000000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1087281214819/2000000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3949980636379/10000000000000:ℚ), (1974990318191/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2732848051707/5000000000000:ℚ), (2732848051711/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(394055540821/5000000000000:ℚ), (394055540823/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(3025009681809/5000000000000:ℚ), (6050019363621/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5534536909059/5000000000000:ℚ), (11069073818141/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(394055540821/2500000000000:ℚ), (394055540823/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11068998017107/10000000000000:ℚ), (2767249504291/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5534536909059/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2767249504291/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3588292107203/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21593/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using ((by norm_num : (11069/10000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2767249504291/2500000000000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay429_rateCell0 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21593/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) := by
  have hpI : (⟨(76/25:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21593/25000 : ℝ)
  have h6 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v8 : ℝ := (3407/25000 : ℝ)
  have h8 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v10 : ℝ := (28407/25000 : ℝ)
  have h10 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(50/153:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (103191/125000 : ℝ)
  have h14 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/76 : ℝ)
  have h18 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/76:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/11628:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3193532286069/5000000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6387064572138,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6387064572138,6405806964567)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(22457546219/10000000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (22457546219,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (22457546219,23370804350)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(20562276533121/2500000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,83397260867291)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(86899916439/156250000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5561594652096,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5561594652096,5582962318737)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13193532286069/5000000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(22457546219/5000000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(41147010612461/5000000000000:ℚ), (83444002475991/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(243149916439/156250000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(243149916439/312500000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6865615972453/5000000000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13193532286069/5000000000000:ℚ) (13731231944906,13759906625310)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13734418476434,13763120821469)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(2489143732837/1250000000000:ℚ), (4019023060061/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147010612461/5000000000000:ℚ) (19913149862696,20003592013548)) (right:=powerIntervalFromScaled (83444002475991/10000000000000:ℚ) (20003662507510,20095115300305)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9207731898441/10000000000000:ℚ), (576052047767/625000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (243149916439/312500000000:ℚ) (9207731898441,9212700691916)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9216832764272)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14468484380107/10000000000000:ℚ), (731730240263/500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14319306287399/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14353168428812)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(3254148269649/2000000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(1084716089883/2000000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(1970330900879/5000000000000:ℚ), (1979576958539/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(268269759737/500000000000:ℚ), (5531515619893/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(48947952233/625000000000:ℚ), (792268101559/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-366266591939/2500000000000:ℚ), (-293013273551/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21593, 12500, -1⟩ ⟨21593, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-938493234213/10000000000000:ℚ), (-935747349331/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-717947324173/2500000000000:ℚ), (-1422335970983/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1088332235229/10000000000000:ℚ), (-1077290289133/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(1940577637503/2000000000000:ℚ), (1941997707499/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13193532286069, 10000000000000, 1⟩ ⟨26405806964567, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-2699580193181/2500000000000:ℚ), (-1347522309581/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-9965218430947/5000000000000:ℚ), (-19930436861893/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3407, 3125, -3⟩ ⟨3407, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-46579034051/10000000000000:ℚ), (-44758870699/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-46579034051/5000000000000:ℚ), (-44758870699/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(57010736019303/10000000000000:ℚ), (5780657623659/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56917577951201/10000000000000:ℚ), (7214632311899/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(173029436971651/10000000000000:ℚ), (22076774874411/1250000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10367997209951/5000000000000:ℚ), (21461364551937/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(21077133659373/10000000000000:ℚ), (4243181369721/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨41147010612461, 40000000000000, 3⟩ ⟨83444002475991, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-479912428703/10000000000000:ℚ), (96057723141/2500000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(187802113957/10000000000000:ℚ), (102972205017/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(2960258467/400000000000:ℚ), (81536561769/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(7941478277/2000000000000:ℚ), (22551038251/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(3020423041461/5000000000000:ℚ), (3029669099121/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(4370094359669/5000000000000:ℚ), (8867601991269/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(2060053209589/2000000000000:ℚ), (1397818958161/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4501313455921/5000000000000:ℚ), (4958120870729/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9042334303227/10000000000000:ℚ), (249033595449/250000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2878746559573/10000000000000:ℚ), (3059766505313/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(1847022944301/625000000000:ℚ), (8650764848363/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-958660486801/5000000000000:ℚ), (-1917320973601/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨103191, 62500, -1⟩ ⟨103191, 62500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-214086614971/2000000000000:ℚ), (-1066336207313/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3275525209057/10000000000000:ℚ), (-3241662070231/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(51/25:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(3368507580661/5000000000000:ℚ), (845362349723/1250000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (6737015161322,6762898797784)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (6737015161322,6762898797784)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3275525209057/10000000000000:ℚ), (-3241662070231/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(243149916439/156250000000:ℚ), (7791481159369/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2104877605597/10000000000000:ℚ), (-52006512047/250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2509262759871/10000000000000:ℚ), (-124777057597/500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨243149916439, 156250000000, -1⟩ ⟨7791481159369, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(390663546343/10000000000000:ℚ), (429002277991/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(200811424973/1250000000000:ℚ), (1608079246049/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(3137988137/500000000000:ℚ), (2759478639/400000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(3137988137/500000000000:ℚ), (2759478639/400000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(61335091911/10000000000000:ℚ), (2510754979/400000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(61335091911/5000000000000:ℚ), (2510754979/200000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(999854836731/2000000000000:ℚ), (2811888098053/5000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (103191/125000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(731730240263/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(576052047767/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (1847022944301/625000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(2811888098053/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(103191/125000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (731730240263/500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (576052047767/625000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(1847022944301/625000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (2811888098053/5000000000000 : ℝ)≤(1847022944301/625000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary76d25To153d50 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    1<affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p ∧ affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (76/25 : ℝ) (153/50 : ℝ),
      0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21593/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21593/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21593/25000 : ℝ) := by
    intro x hx
    exact localReplay429_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay429_anchorFacts.1 localReplay429_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(76/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))).trans localReplay429_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP153D50N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232977401150, 10232977401153), (10467701303804, 10467701303807), (10704158040262, 10704158040265),
  (10942334252950, 10942334252953), (11182216882906, 11182216882909), (11423793158860, 11423793158863), (11667050586859, 11667050586862),
  (11911976940412, 11911976940415), (12158560251118, 12158560251121), (12406788799741, 12406788799744), (12656651107715, 12656651107718),
  (12908135929050, 12908135929053), (13161232242612, 13161232242615), (13415929244750, 13415929244753), (13672216342267, 13672216342270),
  (13930083145700, 13930083145703), (14189519462894, 14189519462897), (14450515292857, 14450515292860), (14713060819882, 14713060819885),
  (14977146407916, 14977146407919), (15242762595166, 15242762595169), (15509900088926, 15509900088929), (15778549760622, 15778549760625),
  (16048702641054, 16048702641057), (16320349915826, 16320349915829), (16593482920963, 16593482920966), (16868093138695, 16868093138698),
  (17144172193405, 17144172193408), (17421711847736, 17421711847739), (17700703998839, 17700703998842), (17981140674770, 17981140674773),
  (18263014031009, 18263014031012), (18546316347119, 18546316347122), (18831040023520, 18831040023523), (19117177578380, 19117177578383),
  (19404721644615, 19404721644618), (19693664966997, 19693664967000), (19984000399364, 19984000399367), (20275720901923, 20275720901926),
  (20568819538648, 20568819538651), (20863289474763, 20863289474766), (21159123974313, 21159123974316), (21456316397815, 21456316397818),
  (21754860199983, 21754860199986), (22054748927533, 22054748927536), (22355976217054, 22355976217057), (22658535792945, 22658535792948),
  (22962421465431, 22962421465434), (23267627128621, 23267627128624), (23574146758645, 23574146758648), (23881974411836, 23881974411839),
  (24191104222977, 24191104222980), (24501530403591, 24501530403594), (24813247240295, 24813247240298), (25126249093189, 25126249093192),
  (25440530394307, 25440530394310), (25756085646102, 25756085646105), (26072909419980, 26072909419983), (26390996354878, 26390996354881),
  (26710341155879, 26710341155882), (27030938592869, 27030938592872), (27352783499228, 27352783499231), (27675870770565, 27675870770568),
  (28000195363480, 28000195363483)
]

def supportGrid310SharedP153D50N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP153D50N64[i.val]!⟩

theorem supportGridValid310SharedP153D50N64 : supportGrid310SharedP153D50N64.Valid (153/103:ℚ) (153/103:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[333940125952308520831820339409087302649498355825817465581446934549061492176467884028876694791506634588730616698974752425205924962654749068039374281422276738930405052581620164046367805389352560275004251509375190076269989862423320047738339004903402238412641253685025507071989815106203778609112641608835093510926355204214631520556306188923159857853752889160737082813727567147836929908259530822978892683931847532887776,
  105501543931873634705374130409210680311235900673716103055697041311194741675825106427187577715980046950843419950541864149177614017816340699116024271990739582033191239205045122579500714524916751693863299697430421068000060755619429436443768317586547681271700201104832249684172202458421199496974655901914097785530076701904499046932488979042080043023483026209768654950541294584480348158627551814460599147447908041085812,
  16724706539111910006227492]

private def localReplay431_model : ClippedChartReplay 64 33 7 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(83292557191/625000000000:ℚ),(39095972291/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 33 7 1 :=
  .split 1 true
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3161304028437174128371648217148061517865574155293639415595857683487856556614300516059126503429993823916118294142844006404595426638548508507464101487722522868527317814660999069111998993837145112706893915808740189312161933606078531579857498595065986 (-455135781235195599471/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3127806997464288292932222255140893903706949397096379231142231752390254698104104143976378077947908343226737506870195296507876010202623996476177594078732927978406087647775378095577269818885432544193460827285060080039347947959647953103183262764269696 (-90062636382519531/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2975857482726664902426394801337788542293817632350171046483516277170652144236506190174161189361116205305752895763282810112287830351772192789726283711025933167170607275953441846157377152018138264647288860684372525453288879439156650441674535090413696 (-10710921941271411/3125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2865499942436512896224988456583351486968428108676659050711030617377208228794747051159897323663581706664077722245629356861591982768475617525431241740919648789279990373232302471067131733138870423940729270246124074134427769728889877412772350723145856 (-41254859743330947/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2685052922875575963981668252815477225803849669578315782191890594644780784693553187047437029807188575023293172399731937223087501790973904343088535091937214850575559048789306017899816867311247319400990960361692473881342082949463907365153878304276610 (-38656948429490157/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3054200348955609909839162258757932750154365283163701451287836198310898628588346788236965506708629401154690987887641067336115320227027974770937886002681544269149209733011406250839251877797241610965018776427140917459206123922864270894274492643233920 (-3517727705289261/1000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2806386067016110787102609525999554863338454841432376744116129912871903952591961106388783546095591331012939127346154010843434285572354140548514112979369525606133795154766057191766828647270323387568838256388638673939645132682666837286498057819041922 (-40403792164934697/12500000000000000:ℚ) true))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤33) (j : Fin n) :
    Fin 33 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough33 : ∀ j : Fin 1,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 1,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay431_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay431_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h33 : j.val<33
  · let offset : Fin 1 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay431_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay431_supportThrough33 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed344Ordinary76d25To153d50Support16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (76/25:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed344Ordinary76d25To153d50 {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (344:Fin 409)).1 (representativePattern (344:Fin 409)).2) : False := by
  rw [show representativePattern (344:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed344Ordinary76d25To153d50Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (419015420007/400000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(153/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (419015420007/400000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay432_supportWords : Array ℕ := #[340348345769287805492896951922501228998975917403647293459326531770015696939438581681389383117384141178979406287584512120410940760642899066017518534579129901226766676967573751973416132267753300060702516814573734988153149385525172263797505173907140671843315034239602927734221235821112690050902009122014441815112672258137088235188336256525131798449230620972423926844839227866532614621185634205592505281593983239833833,
  1424768716394465517266521270962282000921617613686315201802317865659665266930770053007547407010372642157907525368880552060583558226]

private def localReplay432_model : ClippedChartReplay 64 21 6 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay432_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(485384702797/500000000000:ℚ),(171187963357/1250000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay432_tree : ClippedChartTree 21 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3124279305266117895037667140801739721815825846697700522355628473860550255123898760929267231144773817949136069896539567872395663527723098153759135591598235405595396727504227803884002207146113770839562627455181534044894037935780672116921187438751874 (-899610600339863890971/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095495883277063048588670989872550237957422312613323457600142561026036355775928639770874667737025609880994438890991155729682743856812949769757451857706347507766223087509924333479985059496432041362215345981812028826882838255736719041330059947319426 (-35652905381165485239/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2878860533558563278348527666412422195555848578047451834335952905651562764099910791736837704963762272790607719771195495951900904054658292285486921976851515814780012411267878914991985574524896993752736645166984771124204363655316314110351954764349568 (-331577710533980091/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3014696296527435387066771091036647238487276115351358654698680621556137750682816136983603067057998313122260863457316644111911790468899968319434588007046668913652045160238025315830286110366457946057279246901082984653570054161960948131052838035697792 (-434028528120443335707/125000000000000000000:ℚ) true))

private theorem localReplay432_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay432_model.capPower j) (localReplay432_model.caps j) (151/50:ℚ) := by
  decide +kernel

private theorem localReplay432_support_checked : ∀ j,((localReplay432_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 21,((localReplay432_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_tree_checked : localReplay432_tree.check localReplay432_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed345Ordinary151d50To303d100Support16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay432_model.core.parameters p X localReplay432_model.core.orders localReplay432_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay432_model.core.signs i (localReplay432_model.core.orders i 0))
    (bank : ∀ j,(localReplay432_model.bank j).eval (chartPoint p X)≤(localReplay432_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay432_model.core.orders localReplay432_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay432_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay432_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay432_model,asRow,Row.eval]
    simp
  exact localReplay432_tree.sound ⟨hCore,localReplay432_cap_checked,bank⟩ ranges localReplay432_tree_checked

theorem exclude300Mixed345Ordinary151d50To303d100 {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (345:Fin 409)).1 (representativePattern (345:Fin 409)).2) : False := by
  rw [show representativePattern (345:Fin 409)=(localReplay432_model.core.orders,localReplay432_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay432_model.core.parameters.k:ℝ) (localReplay432_model.core.parameters.A:ℝ)
      (localReplay432_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay432_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay432_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay432_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)+(localReplay432_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay432_model.core.signs i (localReplay432_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed345Ordinary151d50To303d100Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay433_supportWords : Array ℕ := #[457437718817890499953944417948751788347143893103582889380363397375343310283675873791957552309212850742537584305621853179791645487177633091751702050839460475117597239706377566909948786400614782326588457620020672642747543439679910049810750284115892616203995550991538925393171780898424810603375925309255652187456258022379467578072024288474554262777647163336582122980238888118154053399293413974895053189609616646545634,
  660015264225914421444975931480363216777927099099724343179420848592892089627971535541045065195858531735004520565788267895809931589949810595283264906062365005012035597045258094399149132367712122331973392275681]

private def localReplay433_model : ClippedChartReplay 64 24 6 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay433_tree : ClippedChartTree 24 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3141478693134721519837026931925241940792361729219342305193422261973473581113394186863488772111795231216977894756529597179031046192449476241646242562453211030428731131996407309607121797324017457258600709508539132404495246959603322215206082586726530 (-9045630425834030217/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3111025845172828179943431971319363748510959382390425933034708960677294795168096604414439928538622489395684838355512980628991454083964302820987132414595163987065314892516851599451916159102703898590623117360996543020248274588790373245538597985026178 (-1791588782419384367307/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2919471893133498252315563084243559605433355386592570742964383434514255630820828483726497643420175010599880588558536375563018397804706536695785561553629418689815731647120831655458755103513874370842592806002454108593861263655197457654980028505391232 (-1681275965489527383/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3030826588097611029891109212755068818911615059010712223320370763324213230827151887988285847978293405338362607526480078174954133045144616031555186416310498134704717180423072572397700939214861477638580374214191388641946102260294305273157963572916352 (-218175416366125716393/62500000000000000000:ℚ) true))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 24,((localReplay433_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed345Ordinary303d100To76d25Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed345Ordinary303d100To76d25 {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (345:Fin 409)).1 (representativePattern (345:Fin 409)).2) : False := by
  rw [show representativePattern (345:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed345Ordinary303d100To76d25Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay434_supportWords : Array ℕ := #[864814587256459315750148055058680723170743500268041207213961553241683169575933706036561683060997214993506765427027390715944460198519812469658376043987150945896222832650262541788636590974570394659755797253104707233134037314638846838510788658907590661176561881873076071587753079920436285237017726520216161276106202417766464882891240367049662142137341268050220834476545789119010919548679693442128402346249294600913912,
  141613256308315667025059426745142037271061235458884447244671266407474349663346032431473096767113522331732555431930994954393144156322407189836559866636010072856603079408826020046368129590522484125228840622903796517679664608018784170067206150783739104308235427751835482279568769927563626816681237777914509800473005549094165084660150601612348223091226581690804593636]

private def localReplay434_model : ClippedChartReplay 64 30 9 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay434_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay434_tree : ClippedChartTree 30 9 1 :=
  .split 1 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3161299704646565316210839447026760409855429104652003641481657645214817552759864714248391085828380206771369934271644411945515387934541990363481634542428930016383900754382373973328677653608079396255164730138334522298174733630709295851086116471726208 (-1820540694379417002171/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3044327988930692188736994980959898394912218445187212104739297108525293343346994673926407871001182877233481097471763022933510607126110572157742618098379425654194820892094342734306569645599828704911711954290505943468035253616645971653951520788291712 (-175317855917747979/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2929697631876426566039400144937688310101055047624851431362706552658565479175162681997636109211301894329038793336863629986685797702131532978716207243435968513064154428552598224031884995517440005732113385744132433543219449306912980690496692905255040 (-168716479838229819/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2848651563015165154034874482361200069307010932755783103238160083165352835838813754545161914815003194687385817251017231570488416827960270341769500867680392920002226967594249675521838015291507466544123537219513704804780980662526608488906111638638720 (-82024585065143817063/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3131834452134816316913282786979843376532188549191517031507817202842025006026583286541151934100722782054382151940700031131479381018616746002036151589716922066010327487055850221075566495668582146347055459105000880745131968691728038795396634770346114 (-1803572052038112689361/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2938417936126477096705095357823718590559981631017937290948200588281636000091307226095669368461452360498056267713776854878330252415157150317297102992583292025346683828042063544071392356391352160457341156259430363328322634059009006807237533490995328 (-84609334278495867/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3050897988760795205947617708251584549096696545871241800719890871742222193988812971217869712294709626584300767258645290685858198430351395171348862835656318143598987457408084950433258224084928145993927375376362257542757142449640510451912437517271168 (-439240516336069957059/125000000000000000000:ℚ) true))

private theorem localReplay434_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay434_model.capPower j) (localReplay434_model.caps j) (76/25:ℚ) := by
  decide +kernel

private theorem localReplay434_support_checked : ∀ j,((localReplay434_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 30,((localReplay434_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_tree_checked : localReplay434_tree.check localReplay434_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed345Ordinary76d25To153d50ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay434_model.core.parameters p X localReplay434_model.core.orders localReplay434_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay434_model.core.signs i (localReplay434_model.core.orders i 0))
    (bank : ∀ j,(localReplay434_model.bank j).eval (chartPoint p X)≤(localReplay434_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay434_model.core.orders localReplay434_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay434_model.core p (76/25:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay434_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay434_model,asRow,Row.eval]
    simp
  exact localReplay434_tree.sound ⟨hCore,localReplay434_cap_checked,bank⟩ ranges localReplay434_tree_checked

theorem exclude300Mixed345Ordinary76d25To153d50Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (345:Fin 409)).1 (representativePattern (345:Fin 409)).2) : False := by
  rw [show representativePattern (345:Fin 409)=(localReplay434_model.core.orders,localReplay434_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay434_model.core.parameters.k:ℝ) (localReplay434_model.core.parameters.A:ℝ)
      (localReplay434_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay434_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay434_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay434_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)+(localReplay434_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay434_model.core.signs i (localReplay434_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed345Ordinary76d25To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (419015420007/400000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(153/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (419015420007/400000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay435_supportWords : Array ℕ := #[324322510448196392447808824377822354777169182443798048562090281597903417953036173639717605267916010078346183199596349242124278410200832977260471609031055999148684074372190847930560285881898017926202267790079038542914692590722243051856766692538947049681393393885494399256941507876007080978236072983294490037249852936683127150079792957974782120225833347277699696134407491011986502220505254600717841511873608974925464,
  580929557407052390424124505784111409306867755049995478955261541646861554742542148213998856586466243329294254412767934853100287077383330012405316672091762531765475647205958506637877618577399236988759154371833249856400950948586154809070023412508228388509683728325260572521266763441671004452177084051961134568416017213563294936118982861354052892564856374181543079928604588425760726705342494080971735240882156914017658,
  2468223180347952629286980396104772042502756012797850002395312055624622277945224443926813608100443400298434403438402374385674649413764993500866621287609045619763271197461376006181592]

private def localReplay435_model : ClippedChartReplay 64 39 10 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay435_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(672315176979/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay435_tree : ClippedChartTree 39 10 1 :=
  .split 2 false
  (.split 1 false
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3124034620392748702617331105731041094882430292558382669334142494116534410941649636464709160646222747803102237680520361063547542517168902374004028907808169381170691819834752505829203450165815322200224161507325787426993524787697906061496040989053056 (-11244251919008973087/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3061103749507356398568351146135885582538353488817824150161465551268671834919276504778872179923251551604931888359841863994078976694222103021798453440822475244095941251103090456791867836186519748896729219052995010642381041009301784169847392901234944 (-8814197111827676367/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2878053026591968366814041701315566354080783317348873982469594255794845647352591146067989730178434821984506486616398239474955573064764889821528822334270116299011086481178232513768188914263624627920173701412878677217999235984618559271671613613199488 (-414355881476766134457/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2990647894099803054330817280610293762234903566749274454587504072544948763339243407024053210062807850067504115181607010889269472866002300402273017714330586591485926909111406265622639997457668619503998430855790096992821691533749148641355160380514434 (-344453015993538519/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3105813463500032117004723639019238143503396275252259641008459765588242720755218450684683419793953446072388194672562639614373225489588337167443114853475671720172919968341415582689071410288073423303894966001913169847672011067663471040473638345146631 (-357717401680112553/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3043072162181211806209336726318492744801543077694821668956578429257178879006118306055391206427190064356318478901864612274633475057827622283596974037626889703432063698446853790717299010788401087742928740298358404352774054635958002997694676518076679 (-876227695380480934089/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3025686382471664688349101013516975566615435735071219228103222511640187647633856972667038712476900265065077986421481818521259093150739859844651185489214778537171409780437681815181953002951574406307095311867256198687396357381994726008419064848056450 (-217805394739019237403/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2753447033429869624542522237257623547353040318165708425256336362860068511393980834426991753486806517256046580415112108308002274056894106753987079857361806741485460881975912361534880557704570295735480305729989827881796415826723739049184641493934210 (-222457287279502483449/62500000000000000000:ℚ) true)))

private theorem localReplay435_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay435_model.capPower j) (localReplay435_model.caps j) (151/50:ℚ) := by
  decide +kernel

private def localReplay435_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤39) (j : Fin n) :
    Fin 39 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay435_supportThrough32 : ∀ j : Fin 32,((localReplay435_model.core.support (localReplay435_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay435_model.core.support (localReplay435_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay435_supportThrough39 : ∀ j : Fin 7,((localReplay435_model.core.support (localReplay435_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 7,((localReplay435_model.core.support (localReplay435_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay435_support_checked : ∀ j,((localReplay435_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay435_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay435_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h39 : j.val<39
  · let offset : Fin 7 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay435_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay435_supportThrough39 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay435_tree_checked : localReplay435_tree.check localReplay435_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed350Ordinary151d50To303d100Support16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay435_model.core.parameters p X localReplay435_model.core.orders localReplay435_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay435_model.core.signs i (localReplay435_model.core.orders i 0))
    (bank : ∀ j,(localReplay435_model.bank j).eval (chartPoint p X)≤(localReplay435_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay435_model.core.orders localReplay435_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay435_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay435_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay435_model,asRow,Row.eval]
    simp
  exact localReplay435_tree.sound ⟨hCore,localReplay435_cap_checked,bank⟩ ranges localReplay435_tree_checked

theorem exclude300Mixed350Ordinary151d50To303d100 {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (350:Fin 409)).1 (representativePattern (350:Fin 409)).2) : False := by
  rw [show representativePattern (350:Fin 409)=(localReplay435_model.core.orders,localReplay435_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay435_model.core.parameters.k:ℝ) (localReplay435_model.core.parameters.A:ℝ)
      (localReplay435_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay435_model.core.orders localReplay435_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay435_model.core.orders localReplay435_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay435_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay435_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay435_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay435_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay435_model.core.parameters.firstTail:ℝ)+(localReplay435_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay435_model.core.signs i (localReplay435_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed350Ordinary151d50To303d100Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay436_supportWords : Array ℕ := #[516751699446818731339568535954918815083275125214575246970215010937957098162942781498396670102639182462471728738154100393588821085574904923845604125883662619122689293621706287404612067057544313499727637855890198902275595554826315232270845069239669032033925473346297588832364302495026259045417614713948376800944922130700585704869388583743129718661198459027627342631798483016657050419242438370013812530351223606982234,
  862696943064115471887712906069828129089684935187162016230064053134465690795619015291841883018049611884683143094322997644141209337859388807779550385786930128155898523845731576515485257264603799839831271563064464326003850909500878554279095218900061597377019126378315422608199977673495731020342793990818759032453557636023994671028449641772527639918286994426851480925143221689585476497585557292238633677775474645091428,
  405687085644639811345808531705545522772948575934080518355245295253230619997517794511911775235150572541711187887591086707675945130]

private def localReplay436_model : ClippedChartReplay 64 37 8 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay436_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2687400229477/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(301454018329/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay436_tree : ClippedChartTree 37 8 1 :=
  .split 2 false
  (.split 1 false
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3143515198511475932882626070130786653898574572621247577544206835709326854403653005548129421284371486079406396700927238028073325967454083280950150062416156572946563435433196523067646079284098727164151005475495362547673678258745894558100767949402240 (-113143677674336896791/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2893931678758096942122412465592190044387049720181448947251105384579525845742972731219170566272551415775864641503730305708337387914579830460402968499233515240489606755408445988687428845177410550283760165289186189875054613469517993207650494329868416 (-166656775592639903013/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3009741180395864150355380226305720737490908118188765426703986477689417114081644132999269229370955320858957808682516502082209865385890084897610774147646861490426471348709285160097196366108844470661700624823821574366124905297212874226534247346241664 (-1733260569441525447/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3120195719458469654077092486461136591869430965533116419105993216172069605587817791181512394791061000247485326945334417258552449991197126219780311466940470391216887680377016005466888543140615151863171352618776293477103340587246919701412970364895493 (-89843475245867097/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3060940878045447584021106847060300743969155496149945135469546087946815490729461738032109927947556835014296545693125589885493965056223539330611188276840593237125643104414589242726964762798600774258575459195433343881193501114255446793687279751844101 (-881372834546255652213/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3038229646933990329859717290435510743541993539626153298740234015950534693598420845964227718003421248998981124261909029455412844577557200432961178796595529250665619401514500677253767643021182003171204636918832575059576761942343384470361969878814850 (-1749666653786387289/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2746879013166551627424358719316345899412150027297980951812903668377158255217804967564978401430879054386836875825182006157749613607581511113131397384406436760775328380034391123312654193655413756583490740097390991820326076281682745966405734032015490 (-35764549123633293981/10000000000000000000:ℚ) true)))

private theorem localReplay436_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay436_model.capPower j) (localReplay436_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def localReplay436_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay436_supportThrough32 : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_supportThrough37 : ∀ j : Fin 5,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_support_checked : ∀ j,((localReplay436_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay436_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay436_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay436_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay436_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay436_tree_checked : localReplay436_tree.check localReplay436_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed350Ordinary303d100To76d25Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay436_model.core.parameters p X localReplay436_model.core.orders localReplay436_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay436_model.core.signs i (localReplay436_model.core.orders i 0))
    (bank : ∀ j,(localReplay436_model.bank j).eval (chartPoint p X)≤(localReplay436_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay436_model.core.orders localReplay436_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay436_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay436_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay436_model,asRow,Row.eval]
    simp
  exact localReplay436_tree.sound ⟨hCore,localReplay436_cap_checked,bank⟩ ranges localReplay436_tree_checked

theorem exclude300Mixed350Ordinary303d100To76d25 {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (350:Fin 409)).1 (representativePattern (350:Fin 409)).2) : False := by
  rw [show representativePattern (350:Fin 409)=(localReplay436_model.core.orders,localReplay436_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay436_model.core.parameters.k:ℝ) (localReplay436_model.core.parameters.A:ℝ)
      (localReplay436_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay436_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay436_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay436_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)+(localReplay436_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay436_model.core.signs i (localReplay436_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed350Ordinary303d100To76d25Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay437_anchorFacts :
    (11069/10000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    scalarEnvelope (76/25 : ℝ) (103191/125000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/(76/25 : ℝ))≤1 := by
  let v0 : ℝ := (76/25 : ℝ)
  have h0 : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21593/25000 : ℝ)
  have h8 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v10 : ℝ := (3407/25000 : ℝ)
  have h10 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v12 : ℝ := (28407/25000 : ℝ)
  have h12 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (103191/125000 : ℝ)
  have h16 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(1601451741141/2500000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(23370804347/10000000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2791481159367/5000000000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(6601451741141/2500000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(23370804347/5000000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(41147923870589/5000000000000:ℚ), (82295847741187/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7791481159367/5000000000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7791481159367/10000000000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2752624164293/2000000000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6601451741141/2500000000000:ℚ) (13763120821465,13763120821468)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13763120821466,13763120821469)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(2500467257307/1250000000000:ℚ), (20003738058459/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147923870589/5000000000000:ℚ) (20003738058456,20003738058459)) (right:=powerIntervalFromScaled (82295847741187/10000000000000:ℚ) (20003738058456,20003738058459)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4605944459177/5000000000000:ℚ), (4605944459179/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7791481159367/10000000000000:ℚ) (9211888918354,9211888918357)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9211888918358)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7267151948289/5000000000000:ℚ), (7267151948293/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16309218222287/10000000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1087281214819/2000000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3949980636379/10000000000000:ℚ), (1974990318191/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2732848051707/5000000000000:ℚ), (2732848051711/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(394055540821/5000000000000:ℚ), (394055540823/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(3025009681809/5000000000000:ℚ), (6050019363621/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5534536909059/5000000000000:ℚ), (11069073818141/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(394055540821/2500000000000:ℚ), (394055540823/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11068998017107/10000000000000:ℚ), (2767249504291/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5534536909059/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2767249504291/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3588292107203/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21593/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using ((by norm_num : (11069/10000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2767249504291/2500000000000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay437_rateCell0 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21593/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) := by
  have hpI : (⟨(76/25:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21593/25000 : ℝ)
  have h6 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v8 : ℝ := (3407/25000 : ℝ)
  have h8 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v10 : ℝ := (28407/25000 : ℝ)
  have h10 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(20/61:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (103191/125000 : ℝ)
  have h14 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/76 : ℝ)
  have h18 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/76:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (5/4636:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(159910722591/250000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6396428903640,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6396428903640,6405806964567)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(916385001/400000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (22909625025,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (22909625025,23370804350)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(20562276533121/2500000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82821193907312)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5572268243249/10000000000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5572268243249,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5572268243249,5582962318737)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(659910722591/250000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(916385001/200000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(41147462691267/5000000000000:ℚ), (20716983879003/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15572268243249/10000000000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(973266765203/1250000000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(4399076471/3200000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (659910722591/250000000000:ℚ) (13747113971875,13761512737570)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13748715106028,13763120821469)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19958243337053/10000000000000:ℚ), (50123436331/25000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147462691267/5000000000000:ℚ) (19958243337053,20003664308614)) (right:=powerIntervalFromScaled (20716983879003/2500000000000:ℚ) (20003700070274,20049374532400)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9209808894281/10000000000000:ℚ), (4607184307207/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (973266765203/1250000000000:ℚ) (9209808894281,9212294851250)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9214368614414)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(580049934777/400000000000:ℚ), (14584424464233/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14336171848731/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14353168428812)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(4072476337069/2500000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(217198737977/400000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3945303190941/10000000000000:ℚ), (988644977633/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(5415575535767/10000000000000:ℚ), (219950065223/400000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(392815692793/5000000000000:ℚ), (790191105719/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-366266591939/2500000000000:ℚ), (-293013273551/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21593, 12500, -1⟩ ⟨21593, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-938493234213/10000000000000:ℚ), (-187423857209/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-57248087287/200000000000:ℚ), (-356105328697/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-216878152329/2000000000000:ℚ), (-1078869747627/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(970643639207/1000000000000:ℚ), (1941997707499/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨659910722591, 500000000000, 1⟩ ⟨26405806964567, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-539718964957/500000000000:ℚ), (-10785306139697/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-9965218430947/5000000000000:ℚ), (-19930436861893/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3407, 3125, -3⟩ ⟨3407, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-46579034051/10000000000000:ℚ), (-45659883509/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-46579034051/5000000000000:ℚ), (-45659883509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(57010736019303/10000000000000:ℚ), (57407277047467/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56917577951201/10000000000000:ℚ), (57315957280449/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(173029436971651/10000000000000:ℚ), (17481366970537/1000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10440071657041/5000000000000:ℚ), (4248467785657/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2634655440993/1250000000000:ℚ), (21146631092363/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨41147462691267, 40000000000000, 3⟩ ⟨20716983879003, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-266487778281/10000000000000:ℚ), (165095400341/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(191743587541/10000000000000:ℚ), (40163349397/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(9456082347/1250000000000:ℚ), (79414587333/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(20484051289/5000000000000:ℚ), (43668109159/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1511355022367/2500000000000:ℚ), (6054696809059/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(547913363843/625000000000:ℚ), (2207606706639/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(1314852295177/1250000000000:ℚ), (10959474699481/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(9221441843291/10000000000000:ℚ), (4838841969563/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9262409945869/10000000000000:ℚ), (1944270409657/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2932845838359/10000000000000:ℚ), (755906737369/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(7658360390221/2500000000000:ℚ), (33146481554327/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-958660486801/5000000000000:ℚ), (-1917320973601/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨103191, 62500, -1⟩ ⟨103191, 62500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-214086614971/2000000000000:ℚ), (-1068382677331/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-816205219577/2500000000000:ℚ), (-1623941669543/5000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(51/25:ℚ), (41/20:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1349988914549/2000000000000:ℚ), (845362349723/1250000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (6749944572745,6762898797784)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (6749944572745,6762898797784)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-816205219577/2500000000000:ℚ), (-1623941669543/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(973266765203/625000000000:ℚ), (7791481159369/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-524140225963/2500000000000:ℚ), (-2084252835021/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2502406179557/10000000000000:ℚ), (-124777057597/500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨973266765203, 625000000000, -1⟩ ⟨7791481159369, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(49872531011/1250000000000:ℚ), (52269168067/1250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(803426888701/5000000000000:ℚ), (321529864179/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(32055145937/5000000000000:ℚ), (33612197019/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(32055145937/5000000000000:ℚ), (33612197019/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(61721667401/10000000000000:ℚ), (15610049589/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(61721667401/5000000000000:ℚ), (15610049589/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(5133735443029/10000000000000:ℚ), (1361442360291/2500000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (103191/125000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14584424464233/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4607184307207/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (7658360390221/2500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1361442360291/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(103191/125000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14584424464233/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4607184307207/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(7658360390221/2500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1361442360291/2500000000000 : ℝ)≤(7658360390221/2500000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary76d25To61d20 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
    1<affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p ∧ affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (76/25 : ℝ) (61/20 : ℝ),
      0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21593/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21593/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21593/25000 : ℝ) := by
    intro x hx
    exact localReplay437_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay437_anchorFacts.1 localReplay437_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(76/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))).trans localReplay437_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP61D20N64 : supportGrid310SharedP61D20N64.Valid (61/41:ℚ) (61/41:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay439_supportWords : Array ℕ := #[346906789478256379699505830896576498087321929448624180495975983053035047092555821545737923969433195620945953542320504464793277580859897585217834305889720929125019328414291897711916825229104838520674572226346660727915019057831990834647243501341772446674776814167250233390275564693572232449741782889816212982413775420347212513702568975443114232598424421726193546955963711423869129780017616059098230513881157522444133,
  852632151367375442893067441698056155489609095172852870916183690276096361144761478135705848191640471725547410664207262293692532355129398765005856999750088295889782108414125226193950386292198161458587999958329209109106994888689646081741969570576323867802147235841683192728273451295101736358114506977627000958966974955843597560927176784804564848242007024336058170461674171554092598292092407490850098366576657213988072,
  451161259881013161127650153121024630321531773519866010190484080868141266480550157498577403245700147912023672655468867393426139358]

private def localReplay439_model : ClippedChartReplay 64 37 9 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay439_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay439_tree : ClippedChartTree 37 9 1 :=
  .split 2 false
  (.split 1 false
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3161014490747970725992424662288953302477424968824627696911621113232461417822765421152542017597832751986510778877246914878250896606485503054538349964056346259425521778235414754425507262499529564070136768584832897913528893104960322631064881941938306 (-91018820135961591687/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2906485335946042568744495571386168118746224254547480016204065226067003493420849353737819149156052025606627405225138076961883459825172178057777954236977594569900822234181237542954818071828381577578587215740495915038337015622296963297083638832939136 (-167379721431947360607/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3029411223893437902607251155227388265566178795232691730195354473960432950258058427840913430624138658390968696196727225906574243259768967174615401437860713744230629297658111438062850919855397498501810025772975822178802789898708332916868295741632640 (-174458824683376353/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3136385476172982036398786659918372203097203413717057887619057012545420088226075922289997870777790001417548909815220400051104812093578910439799470136646820798851105222855221941173441144359515756514970641464398669487601598097565110932810740443971845 (-56443528708446991719/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3077203618261682595570169695425420286255806633523166985981359046559699535239304219987158888927477710196730112170488435240549831868905787890842813758554109871162607445091915200010691115253322275066096648673607714011381741227155312821370923327607045 (-1772111065966609083621/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3055759283845541034804992441470212602022685087565602811462019012483182195049544011737262517774477317634745267817803103279046749782570241115663348806726287038563994986684679666465114039164418780219470600805176375234919482550807718387125652696113282 (-175976163765742923/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2634129452933260742833222003463932356663851160164639734956046860347873847873004237336553231633887326329368548816358295156751250714125242853905283206399794825807992644803055844109842476375610158103576408620708986987931513728342658372736690115891330 (-899546351325785292891/250000000000000000000:ℚ) true)))

private theorem localReplay439_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay439_model.capPower j) (localReplay439_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay439_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay439_supportThrough32 : ∀ j : Fin 32,((localReplay439_model.core.support (localReplay439_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay439_model.core.support (localReplay439_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay439_supportThrough37 : ∀ j : Fin 5,((localReplay439_model.core.support (localReplay439_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay439_model.core.support (localReplay439_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay439_support_checked : ∀ j,((localReplay439_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay439_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay439_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay439_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay439_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay439_tree_checked : localReplay439_tree.check localReplay439_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed350Ordinary76d25To61d20Support16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay439_model.core.parameters p X localReplay439_model.core.orders localReplay439_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay439_model.core.signs i (localReplay439_model.core.orders i 0))
    (bank : ∀ j,(localReplay439_model.bank j).eval (chartPoint p X)≤(localReplay439_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay439_model.core.orders localReplay439_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay439_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay439_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay439_model,asRow,Row.eval]
    simp
  exact localReplay439_tree.sound ⟨hCore,localReplay439_cap_checked,bank⟩ ranges localReplay439_tree_checked

theorem exclude300Mixed350Ordinary76d25To61d20 {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (350:Fin 409)).1 (representativePattern (350:Fin 409)).2) : False := by
  rw [show representativePattern (350:Fin 409)=(localReplay439_model.core.orders,localReplay439_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay439_model.core.parameters.k:ℝ) (localReplay439_model.core.parameters.A:ℝ)
      (localReplay439_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay439_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay439_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay439_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)+(localReplay439_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(61/20 : ℝ))≤(((10463061899531/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(61/20 : ℝ)=(13620/330559 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10463061899531/10000000000000:ℚ)) (p:=(13620/330559:ℚ)) ⟨3, 2, 1⟩ ⟨10463061899531, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay439_model.core.signs i (localReplay439_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed350Ordinary76d25To61d20Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(61/20 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay440_supportWords : Array ℕ := #[808983768929760276441524159690905385276108790430805803804384800669183282808080126948658086717366192518313896236288252811530978955429565372781079597901707189455043426706913100645712456479985093019593938206136092057768824676059107762808708967388324336913696284950960159555826738746792794376333503431956958548722583668012760616725523560656839969924137491714115056559526593566346348910162455134814758077844188135489176,
  832772012646132145831666817411824415020619548446640]

private def localReplay440_model : ClippedChartReplay 64 18 4 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay440_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(485384702797/500000000000:ℚ),(171187963357/1250000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay440_tree : ClippedChartTree 18 4 1 :=
  .split 1 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3124366171782264915376618623810317019793372174864384718450964678758127883762054364201455379695077287834536881257805522753242770898434971565084258622557413528694715703415110390693504380404204660060343714136291410237356827330606820222481717829951616 (-359854244949036664173/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3094128627755145624823849347523980774291338708510439497867501357008482268863359571184473060194248124508444153497171045543115095998024715405902454415298551905805193297855959106921215271341427411485956074101218689591801204054905918749444258712092802 (-178185790131020049/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3011464289094272866379899222541978166955059944790655050108449200823495783840057652669543126430138972895114309111509101677340397117098947810299236742369203400096509284976313390856304349586439729864846650408037807393263351539610172572845665494888578 (-346850578975770561/100000000000000000:ℚ) true))

private theorem localReplay440_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay440_model.capPower j) (localReplay440_model.caps j) (151/50:ℚ) := by
  decide +kernel

private theorem localReplay440_support_checked : ∀ j,((localReplay440_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 18,((localReplay440_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay440_tree_checked : localReplay440_tree.check localReplay440_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed351Ordinary151d50To303d100Support16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay440_model.core.parameters p X localReplay440_model.core.orders localReplay440_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay440_model.core.signs i (localReplay440_model.core.orders i 0))
    (bank : ∀ j,(localReplay440_model.bank j).eval (chartPoint p X)≤(localReplay440_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay440_model.core.orders localReplay440_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay440_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay440_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay440_model,asRow,Row.eval]
    simp
  exact localReplay440_tree.sound ⟨hCore,localReplay440_cap_checked,bank⟩ ranges localReplay440_tree_checked

theorem exclude300Mixed351Ordinary151d50To303d100 {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (351:Fin 409)).1 (representativePattern (351:Fin 409)).2) : False := by
  rw [show representativePattern (351:Fin 409)=(localReplay440_model.core.orders,localReplay440_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay440_model.core.parameters.k:ℝ) (localReplay440_model.core.parameters.A:ℝ)
      (localReplay440_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay440_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay440_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay440_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)+(localReplay440_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay440_model.core.signs i (localReplay440_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed351Ordinary151d50To303d100Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay441_supportWords : Array ℕ := #[811443908114051805851200736543513715507239213970467100454758072995798639498248211798502273537449240202768208086814408039337062080315854332772152736450888429940754163810435077639740259341167949636566274430384606848385931108622923282877832351462228845250953586523630487051248429848182610010038750379466190139446816631864519905381736370202137847924670778523216904259500850370293922170130260734160510621439790655895212,
  12321219540877596681987077]

private def localReplay441_model : ClippedChartReplay 64 17 5 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay441_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay441_tree : ClippedChartTree 17 5 1 :=
  .split 1 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3141670919488294245149731558803310248126677794544584798123973048319954679617211406704747932720647978983626250154780613043062399586110471822732454016815206752880303790253494409187220870195177689142334384034095936552553480460456488199375886266294400 (-5653864741367217213/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3117214543974482300141084365705079449206172448432799624737374546341497306230003340306782299779279680865603720379152329025522242410921584466354423870444719727618127476652924829250701344041038880004316497601710193564657574674778801667179412034756738 (-897576366494360289/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3037892104750257132636463778119999895298228623216416792026540009113267652756075834116919753624936437305176751093607247098905002467579880761015980326282321106900743831862838091561232499302382654208868861356342941118097766347735855343361418505769088 (-218684024655490777233/62500000000000000000:ℚ) true))

private theorem localReplay441_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay441_model.capPower j) (localReplay441_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem localReplay441_support_checked : ∀ j,((localReplay441_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 17,((localReplay441_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay441_tree_checked : localReplay441_tree.check localReplay441_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed351Ordinary303d100To76d25Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay441_model.core.parameters p X localReplay441_model.core.orders localReplay441_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay441_model.core.signs i (localReplay441_model.core.orders i 0))
    (bank : ∀ j,(localReplay441_model.bank j).eval (chartPoint p X)≤(localReplay441_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay441_model.core.orders localReplay441_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay441_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay441_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay441_model,asRow,Row.eval]
    simp
  exact localReplay441_tree.sound ⟨hCore,localReplay441_cap_checked,bank⟩ ranges localReplay441_tree_checked

theorem exclude300Mixed351Ordinary303d100To76d25 {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (351:Fin 409)).1 (representativePattern (351:Fin 409)).2) : False := by
  rw [show representativePattern (351:Fin 409)=(localReplay441_model.core.orders,localReplay441_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay441_model.core.parameters.k:ℝ) (localReplay441_model.core.parameters.A:ℝ)
      (localReplay441_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay441_model.core.orders localReplay441_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay441_model.core.orders localReplay441_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay441_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay441_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay441_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay441_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay441_model.core.parameters.firstTail:ℝ)+(localReplay441_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay441_model.core.signs i (localReplay441_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed351Ordinary303d100To76d25Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay442_supportWords : Array ℕ := #[901252144772710697705221447784701234956824971905174918844151925654446561060459685607307887550554335532269929252410384463236920771075621714227981636727989692084930758606764913745322806527442097502976955230956513413291312394156893456356358538638309126061838063362009537114957166280652772022376673980144396235895292897698084415345738274012395037700988547503294825631119891949175562649851019166539503168056006035259104,
  54682511195246551723503761591064658211857804054774412128164384588677563990044684589090328500532134560754576361608530497952815028186974692228274107083787376439659833132448971744436585034254051793495243336842389073457446437127875820328]

private def localReplay442_model : ClippedChartReplay 64 25 7 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay442_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(83292557191/625000000000:ℚ),(39095972291/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay442_tree : ClippedChartTree 25 7 1 :=
  .split 1 true
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3161302673996742467675592619426807326623840339343218552898974076679965593637034087752245620767269717535401676045048489482129266901511640899416206798457028861941408387299424839333482708581791788537126885996998037244656942117326952066409529808011392 (-455135584554615853719/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3130196360620426722170606756720652216747221952996086460172386861691359583656021523178633628342845021472641589240812509834720692622914281920506135416686537428996207028653583650601260582312443064321006419392850396391454448056382398347671566220415104 (-90131435317624311/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2990495337222720009973156601779243662170504455641387567736774720699578707132170512056353157583281978676934965180849988072975602701377001275073980930999149144151461188373791038925517943665529660334598028946309375270595240313934018426701658034528384 (-43054429351299567/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2883159761911093096230631957155873213466201104869965416215287264920940348664586815401978878528935171992380852944622807831202084281428484672204944039970574726354197492344482816290189906698404836601898805717730199061988115799039104583270157856678016 (-10377277395401033829/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3173066327755979799690340427926498704247470694489132084858073087386788731284193536864239051662838529525187769809995684321977820865420710937233886728902167883316347176691992009914702902903939765689925755667944883263876181823442254312448594700513410 (-482593867598573/156250000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3052165380347807364642527485096615393164237607496328585957840355097708450582396620181020162231542182676443720073637659754630049055187901309603481055848680650222315963765101390999088488447312051973433179891264192926053605175048658485314653304877184 (-1098557464586577/312500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2900231624003668100829544328623951408248235468926664373368179608075580835280048147829392687425402226332913875845609502702237998646934306355227711960121480451374959102639699226938533551466315298883474554084868459507253286458333625077699083052503170 (-20877447302036157/6250000000000000:ℚ) true))

private theorem localReplay442_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay442_model.capPower j) (localReplay442_model.caps j) (76/25:ℚ) := by
  decide +kernel

private theorem localReplay442_support_checked : ∀ j,((localReplay442_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 25,((localReplay442_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay442_tree_checked : localReplay442_tree.check localReplay442_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed351Ordinary76d25To153d50Support16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay442_model.core.parameters p X localReplay442_model.core.orders localReplay442_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay442_model.core.signs i (localReplay442_model.core.orders i 0))
    (bank : ∀ j,(localReplay442_model.bank j).eval (chartPoint p X)≤(localReplay442_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay442_model.core.orders localReplay442_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay442_model.core p (76/25:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay442_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay442_model,asRow,Row.eval]
    simp
  exact localReplay442_tree.sound ⟨hCore,localReplay442_cap_checked,bank⟩ ranges localReplay442_tree_checked

theorem exclude300Mixed351Ordinary76d25To153d50 {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (351:Fin 409)).1 (representativePattern (351:Fin 409)).2) : False := by
  rw [show representativePattern (351:Fin 409)=(localReplay442_model.core.orders,localReplay442_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay442_model.core.parameters.k:ℝ) (localReplay442_model.core.parameters.A:ℝ)
      (localReplay442_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay442_model.core.orders localReplay442_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay442_model.core.orders localReplay442_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay442_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay442_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay442_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay442_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay442_model.core.parameters.firstTail:ℝ)+(localReplay442_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay442_model.core.signs i (localReplay442_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed351Ordinary76d25To153d50Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (419015420007/400000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(153/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (419015420007/400000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay443_supportWords : Array ℕ := #[897366357870980187726497892202825325797778336778069557943538893482475932392145218792460807131798349869934140514866698814003923396400497045985799176928221417964810657785338436702856193917630291823138116782219696186964687388511402716966141036636724014485160586398763892917621689299951452722187898180751761188817239169265307116927750774194803750065771598897608523993094909788553278510730710125188296279031236148157147,
  634448743320799043615467469086804724528808250989666828266488001924966220341824886908705136778458509612775709485524816012290414814676009553347290456643409678133181548793204916101093113105583327091859759934321]

private def localReplay443_model : ClippedChartReplay 64 24 6 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay443_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(485384702797/500000000000:ℚ),(171187963357/1250000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay443_tree : ClippedChartTree 24 6 1 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3124727052016513052637553248863899450562164110392806883005645140018579097682542157395863568250059633651025050890191989919169815306545979052346351642844218008354787137623223231694905224617847479537391191892831644985765302692574858198670640123089152 (-1799479042206907485687/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3092661273875941253948649727419724867083128110928955440543127661110799649682050626241469097621386929128271639848742596170644457907528692921062361920627776765747960303499199512259341172507631708052724322535354105883421373946435878262371938408104192 (-178101286997526471/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2829345030491908808117105315301261196768124769695569048739428612559923847265305081572201038120057385522550444319915823996277430064759855722918200242512874276845514713606215939495840610871405922865229248185215930127485947384914124290242986600046720 (-325874675717907429/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3077251492521556436451016894105765710845906543307520236235001095684804891486089640624833798877145291599371231712513597237084649174111427062248977839669268550601155605153468241720892335391176458385259637099540658072041902462061413071457842963185922 (-354427727841075099/100000000000000000:ℚ) true))

private theorem localReplay443_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay443_model.capPower j) (localReplay443_model.caps j) (151/50:ℚ) := by
  decide +kernel

private theorem localReplay443_support_checked : ∀ j,((localReplay443_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 24,((localReplay443_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay443_tree_checked : localReplay443_tree.check localReplay443_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed356Ordinary151d50To303d100Support16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay443_model.core.parameters p X localReplay443_model.core.orders localReplay443_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay443_model.core.signs i (localReplay443_model.core.orders i 0))
    (bank : ∀ j,(localReplay443_model.bank j).eval (chartPoint p X)≤(localReplay443_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay443_model.core.orders localReplay443_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay443_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay443_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay443_model,asRow,Row.eval]
    simp
  exact localReplay443_tree.sound ⟨hCore,localReplay443_cap_checked,bank⟩ ranges localReplay443_tree_checked

theorem exclude300Mixed356Ordinary151d50To303d100 {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (356:Fin 409)).1 (representativePattern (356:Fin 409)).2) : False := by
  rw [show representativePattern (356:Fin 409)=(localReplay443_model.core.orders,localReplay443_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay443_model.core.parameters.k:ℝ) (localReplay443_model.core.parameters.A:ℝ)
      (localReplay443_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay443_model.core.orders localReplay443_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay443_model.core.orders localReplay443_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay443_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay443_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay443_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay443_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay443_model.core.parameters.firstTail:ℝ)+(localReplay443_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay443_model.core.signs i (localReplay443_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed356Ordinary151d50To303d100Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay444_supportWords : Array ℕ := #[255065101881540508999917816993360592971752509848345796934379602188823528526465381908725236119653357231073744966641847873984486068211809572327419800057726646454812432184979331276313837456465667097850478270312540712439365308445986702091018928750298891432427716082737316803117985995732719357338848326038925084005421443506814509774154299093082593832889241111521336933282012581383124166627195992369331834062757703785781,
  159101356055144703007689315609398187630911777388853343422654374647353144918827898931371411232494003541035465709053884419919627416192582598748279162333338920996656967851204677221686288203792006106016358217632857129901774867680955489067055086637253290598261546631301884971246419044099772]

private def localReplay444_model : ClippedChartReplay 64 27 6 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay444_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(301454018329/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay444_tree : ClippedChartTree 27 6 1 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3142449800877303592505568741060814481513452425277055297507095054516200655553268415828461794351949537659660848978029812287781326499816671801189763015254170265321855975774338209190297492228576606734752634022705097875069313570387914114364728532844800 (-452421323835745610139/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3108777786619418057657999663699575825945752769051768808178810639796649596470043229196153967574050286353687473004957777959761505489620963269329466433456184461708530992312993692101647308648152714767474051107192618985544321697039534388093832844509440 (-1790294098066330071/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2836132183588913746712546818103608828921720913263462549429143638514439272395575868243720718961997441940870889647283406078134985802451846463664899766857223188611621619719108036222816271787887179627458193603669658912995001092196278186564164860063872 (-1633282000672780017/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3099648493452864362634343970150069029245133699023221626006751472893794647719410233488719354829486964127944900666720212858035790529463586515984944100944480563411348518944951504594430745388419635287799989539527229903691590918037162411241818756710658 (-892518358163053641/250000000000000000:ℚ) true))

private theorem localReplay444_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay444_model.capPower j) (localReplay444_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem localReplay444_support_checked : ∀ j,((localReplay444_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 27,((localReplay444_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay444_tree_checked : localReplay444_tree.check localReplay444_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed356Ordinary303d100To76d25Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay444_model.core.parameters p X localReplay444_model.core.orders localReplay444_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay444_model.core.signs i (localReplay444_model.core.orders i 0))
    (bank : ∀ j,(localReplay444_model.bank j).eval (chartPoint p X)≤(localReplay444_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay444_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay444_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay444_model,asRow,Row.eval]
    simp
  exact localReplay444_tree.sound ⟨hCore,localReplay444_cap_checked,bank⟩ ranges localReplay444_tree_checked

theorem exclude300Mixed356Ordinary303d100To76d25 {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (356:Fin 409)).1 (representativePattern (356:Fin 409)).2) : False := by
  rw [show representativePattern (356:Fin 409)=(localReplay444_model.core.orders,localReplay444_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay444_model.core.parameters.k:ℝ) (localReplay444_model.core.parameters.A:ℝ)
      (localReplay444_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay444_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay444_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay444_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)+(localReplay444_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay444_model.core.signs i (localReplay444_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed356Ordinary303d100To76d25Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay445_supportWords : Array ℕ := #[1104848054649640891431136494886964419175009099235804621130220823143674353414073705089021365844394814844847919773069630802243163096996557568614470528335514186165772940751434737249261767796232012658509129678898918479727494407767571213151457834912590573293129097291442164387232491649333810827114038688654262549195841026105312248304413383893811874919843070859654418998454431561640505490637956595440609125639419380826116,
  958024930505256065813459053677901489212014130653296263307132195352026405367084594057388108384588478841041789663549806481599419700159966953841335494458580059251068333454671731208712423776344026362093576128335311380782273675390432385455135081257329204360611779434883562734294481707930930234587084672272127532588410022543398813372036200277274065637569827494002140802116905611563878750069699327016071863159306499623537,
  741038465856625743361697683000684884191241236659823059047392402911739204602929676749292042430606402552827007521925449598990539234]

private def localReplay445_model : ClippedChartReplay 64 37 12 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay445_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay445_tree : ClippedChartTree 37 12 1 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3161191505693619180581073223773820671419205922387287066500447645178813415663265819800701397906914916804525458949416940542166795912841957254607336975396539344327854674740669307041092053168611544274071956538064915051052509675751992265620403359559936 (-910239176756145384249/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3043646106314135765346946258980823628853948337090514156412881427336865642180643489064153819894758177924643592320263422602163870726223363342527942933057794385410721197554963599103851826568247158036947850999037896278604165328672971944136981832249472 (-35055717388296183/10000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2817743023988806089994988380478203537934230758510593668746124153386623590020165156568295709545163050744737118341781613870508528413579816798366651415324481289703120198363401102824238876368889239615022956800577296124604470013025982216186550805500034 (-162269197117993233/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2802515779529520311075961863777026667975518186685250442153813767186645721933149247227627450784389711076429469236363601986552614905734373431094785286460815392755913864542333029950800211382479332131887580292889072446806720847151012218394696334770437 (-80696143246310127/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2635618529953235271998162802209842899318561740939691559620550310212227524526460314089175130249223414881490342883209199579736016898894264737506797031292174916910395085914779100349312180945015909356744383548229121872154992927955760333870432214909189 (-151780946637947829/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3130045991685578460984394121989813546529232692424607029407300422842413755206066631097281073735322755452264992947514839899073936881592589751668210267567219064426732858150233719268664977733168495633164648275485497378419455946474611525673394549620997 (-45063552575353791/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2854433903640384178011116509419055235485488332393899863414502463378201126840084148986206937931115592729094973712483807697051714002903520938371553716734401341512061070098479586642787496590852683801203801473089527662811569989923348301979364985208960 (-20547770932589661/6250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3116099005997406540778316304311153231103381316089448939883558626496722606700329665706673933780730152631649020122784108550904136181126436612307527734299933681643529670424221189607236680196021456770192653609504540822259410522002851728373366653780233 (-11215689337750713/3125000000000000:ℚ) true))

private theorem localReplay445_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay445_model.capPower j) (localReplay445_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay445_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay445_supportThrough32 : ∀ j : Fin 32,((localReplay445_model.core.support (localReplay445_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay445_model.core.support (localReplay445_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay445_supportThrough37 : ∀ j : Fin 5,((localReplay445_model.core.support (localReplay445_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay445_model.core.support (localReplay445_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay445_support_checked : ∀ j,((localReplay445_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay445_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay445_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay445_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay445_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay445_tree_checked : localReplay445_tree.check localReplay445_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed356Ordinary76d25To153d50ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay445_model.core.parameters p X localReplay445_model.core.orders localReplay445_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay445_model.core.signs i (localReplay445_model.core.orders i 0))
    (bank : ∀ j,(localReplay445_model.bank j).eval (chartPoint p X)≤(localReplay445_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay445_model.core p (76/25:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay445_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay445_model,asRow,Row.eval]
    simp
  exact localReplay445_tree.sound ⟨hCore,localReplay445_cap_checked,bank⟩ ranges localReplay445_tree_checked

theorem exclude300Mixed356Ordinary76d25To153d50Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (356:Fin 409)).1 (representativePattern (356:Fin 409)).2) : False := by
  rw [show representativePattern (356:Fin 409)=(localReplay445_model.core.orders,localReplay445_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay445_model.core.parameters.k:ℝ) (localReplay445_model.core.parameters.A:ℝ)
      (localReplay445_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay445_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay445_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay445_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)+(localReplay445_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay445_model.core.signs i (localReplay445_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed356Ordinary76d25To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (419015420007/400000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(153/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (419015420007/400000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay446_supportWords : Array ℕ := #[255626358819425729260306792653820411823585988848911394179131763749014837726782749619656610279863929269334776399515122588824922951593359551537964356983194330869133744134731215097267594033969720562428859442926698654394720572787804942223220493387591747450027821175754342497289932493270396953120125308036203890066034161090212472066378514021505110252799630241916055185091653947324809884446239754193384354305239351457169,
  22727345309491304319867857596927883097325640750101930657184889796762835391978966141109365293253290311020478402110990991019731325885034852957536464006305297598026164506557311532582643232922966177426107289654299411624728667864722650912865397629607980529721845030919926158144189401752629296142929791025371778265652]

private def localReplay446_model : ClippedChartReplay 64 28 6 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay446_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(485384702797/500000000000:ℚ),(171187963357/1250000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay446_tree : ClippedChartTree 28 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3125355590517606187959708769003748138366825569192066220204049748512587981012949506591532882036519314800497111550373613291063988856645641010142862502243400231886935307297744323654392903585493958872809917898674979170614332575111317679144634976960768 (-56245031793909620829/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3089515950630406973736535135099270500697215476948127456815760458273211773257599721241897673437905931551070365372765762630016479668431175326373581682964722246234235542303430896746786798640518151755765517783563460115164554767195844496225892857577728 (-71168063140680693/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2840050501616966279711339114100100110450887113133640747753935688599060074177139182272354771215320955765857458601103646332643192329349771254153492458128325031887345911729564847307851111331145492931936385522140624385089662304630837251318192296693888 (-81776924563482867/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2887507750119164147442091799370828706077745653261335844057492278559166714456290069177850340189463035507053634763583373700827073649990516991010982087537807611590485259212912838502604451884608097245082314390282714373340909361012433985264927291580546 (-332573672048469861/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3113129343257087711763667830988084856386338222041591350607822871193180472023988511102421089104492828712781507407487705811296213669118130255807086211221152583812755036139311033522066612517461047011384223233996840271232015917311023032248401656840452 (-448200031132118263491/125000000000000000000:ℚ) true))

private theorem localReplay446_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay446_model.capPower j) (localReplay446_model.caps j) (151/50:ℚ) := by
  decide +kernel

private theorem localReplay446_support_checked : ∀ j,((localReplay446_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 28,((localReplay446_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay446_tree_checked : localReplay446_tree.check localReplay446_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed357Ordinary151d50To303d100Support16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay446_model.core.parameters p X localReplay446_model.core.orders localReplay446_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay446_model.core.signs i (localReplay446_model.core.orders i 0))
    (bank : ∀ j,(localReplay446_model.bank j).eval (chartPoint p X)≤(localReplay446_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay446_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay446_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay446_model,asRow,Row.eval]
    simp
  exact localReplay446_tree.sound ⟨hCore,localReplay446_cap_checked,bank⟩ ranges localReplay446_tree_checked

theorem exclude300Mixed357Ordinary151d50To303d100 {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (357:Fin 409)).1 (representativePattern (357:Fin 409)).2) : False := by
  rw [show representativePattern (357:Fin 409)=(localReplay446_model.core.orders,localReplay446_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay446_model.core.parameters.k:ℝ) (localReplay446_model.core.parameters.A:ℝ)
      (localReplay446_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay446_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay446_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay446_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)+(localReplay446_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay446_model.core.signs i (localReplay446_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed357Ordinary151d50To303d100Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay447_supportWords : Array ℕ := #[255065101881540508999917816993360592971752509848345703342087178772129735918578451564744966496053879396199479693627651236636178894225038090602688696835822512155760088518533293547599717629647645112936493833585869013810017756720493248491718140816713157483910614098994169184851099349427621811855447840021708312289699086494108630495177994967643551038429884545814859246707563243842556346429392544685287603589096430250156,
  966097300474282437335497919251041515094093677507418333368604696540362025600001332375319194371130783618042971045504701683687357832105052341117809208957355421508325921069427314216368289313739398374453408956319228188669316596474087847401815140629910514651205965005684721688667492174984685796288063233224583096955827172037743427975240788896]

private def localReplay447_model : ClippedChartReplay 64 29 6 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay447_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay447_tree : ClippedChartTree 29 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3142282501437059926402946107481889458869843985976740589810296663212357809572014044642454552821599474325585982343537329882046925069662935314428877240766598479845935842100390835033860487882473510523526082210786850647307722615280712431055906287251712 (-113099308022448891639/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106588255520815275428347979211357537733500815096469981715389426236720558502737531445327188562019295741993492070959954777715827789431494259742981454854452400534667825855924137143648422098295534119210054010429396029140066052768366364427075391029504 (-1789033235203006071/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2851388756892931033555721923555892107736438589737424582849823637277985038363671994815306720667202800583025568130060603160462407302939096047257301630437208338482643013577144232143580084314690225740895466100524378608681075351406654505746887907971200 (-821034004071679989/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2918303584073449492777473154809636400790473253254195932985415897769307691242352225731128625966425722852990230812509704231980025614693280263650407420039623808667207239820415675350355496109309514962052869614131769057850668963232423530261306867155204 (-1680603146098884321/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3126282939415473384480610735258447306101389710370803547442247819101599631659888951529885594842918519684370558825109742357558321963756601677605862487430274924006418908948232075404041245718432749403684450547072522777410958188757030658908376408228100 (-1800375056881418307693/500000000000000000000:ℚ) true))

private theorem localReplay447_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay447_model.capPower j) (localReplay447_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem localReplay447_support_checked : ∀ j,((localReplay447_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 29,((localReplay447_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay447_tree_checked : localReplay447_tree.check localReplay447_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed357Ordinary303d100To76d25Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay447_model.core.parameters p X localReplay447_model.core.orders localReplay447_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay447_model.core.signs i (localReplay447_model.core.orders i 0))
    (bank : ∀ j,(localReplay447_model.bank j).eval (chartPoint p X)≤(localReplay447_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay447_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay447_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay447_model,asRow,Row.eval]
    simp
  exact localReplay447_tree.sound ⟨hCore,localReplay447_cap_checked,bank⟩ ranges localReplay447_tree_checked

theorem exclude300Mixed357Ordinary303d100To76d25 {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (357:Fin 409)).1 (representativePattern (357:Fin 409)).2) : False := by
  rw [show representativePattern (357:Fin 409)=(localReplay447_model.core.orders,localReplay447_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay447_model.core.parameters.k:ℝ) (localReplay447_model.core.parameters.A:ℝ)
      (localReplay447_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay447_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay447_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay447_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)+(localReplay447_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay447_model.core.signs i (localReplay447_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed357Ordinary303d100To76d25Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay448_supportWords : Array ℕ := #[1104608902695784277583477401421872831023047732949956509942754515994484967239768411461409413647405519096494669197861538456904446409001196397828352031441962395156856982638833763039270657949199311244647940665243557630311336304220200845632236897935792644500460986525975116181335014040087241501270850243113241007734407886928435642125328331472272688702743606210433229014804035848186896244544841423702556166680101599653676,
  965927075433035409922805137107295467148068959888370830288421171295700934792613073570312758123005296015716491364684707555164105652828644273116420294374004700738746956291764429910383257735127399428132829445171819324381674242594335785144211189745896221305457832685794170327647008160603013136638914091741260426686444759375183370232360115662]

private def localReplay448_model : ClippedChartReplay 64 29 6 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay448_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay448_tree : ClippedChartTree 29 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3159627647933657296667455552609042159118585994750038431034054312942152305152346195734680835202797056821770717580095875438656680686234419495685004817064693068920869250538498424104711518716934976028808147926440600899285320537678463377608727997120768 (-22744722073650486561/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3123413296891647904202643581825191928253606585756425016077782825060806028647670426447727998146002674235266518385024715609892890768958417264632104576280996122878463227683657380152490595500879653034000929347351977806539472228492070795236980569211136 (-44968061751073911/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2868461504581172903433751200963527721926307755071497724979379106192007782767976214098191511088297956704879543459260087116187198017591189321972173362216727727009292108592778769335324038711754065447973002047134827474643239399038419344153560394248320 (-165189995911088931/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2931945091350415028923238624640552857209459238000773795774652779801458653416607932702480400117364903376093090132677560035680985041738788305018040687110455103954871232218643746429133276781578753317277470479075072813090359876342196179495790045601920 (-168845904538738881/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3141025945373502126992300565256219730966545248163182163414185887195799118337902808861878223755979187718639194984930847282563227207591681818927648492176331730229894263988882175796380222349023287857210440518800626983018597199667338059601140169638148 (-45221632603901611047/12500000000000000000:ℚ) true))

private theorem localReplay448_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay448_model.capPower j) (localReplay448_model.caps j) (76/25:ℚ) := by
  decide +kernel

private theorem localReplay448_support_checked : ∀ j,((localReplay448_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 29,((localReplay448_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay448_tree_checked : localReplay448_tree.check localReplay448_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed357Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay448_model.core.parameters p X localReplay448_model.core.orders localReplay448_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay448_model.core.signs i (localReplay448_model.core.orders i 0))
    (bank : ∀ j,(localReplay448_model.bank j).eval (chartPoint p X)≤(localReplay448_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay448_model.core.orders localReplay448_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay448_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay448_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay448_model,asRow,Row.eval]
    simp
  exact localReplay448_tree.sound ⟨hCore,localReplay448_cap_checked,bank⟩ ranges localReplay448_tree_checked

theorem exclude300Mixed357Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (357:Fin 409)).1 (representativePattern (357:Fin 409)).2) : False := by
  rw [show representativePattern (357:Fin 409)=(localReplay448_model.core.orders,localReplay448_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay448_model.core.parameters.k:ℝ) (localReplay448_model.core.parameters.A:ℝ)
      (localReplay448_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay448_model.core.orders localReplay448_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay448_model.core.orders localReplay448_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay448_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay448_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay448_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay448_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay448_model.core.parameters.firstTail:ℝ)+(localReplay448_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(61/20 : ℝ))≤(((10463061899531/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(61/20 : ℝ)=(13620/330559 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10463061899531/10000000000000:ℚ)) (p:=(13620/330559:ℚ)) ⟨3, 2, 1⟩ ⟨10463061899531, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay448_model.core.signs i (localReplay448_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed357Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(61/20 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (151/50:ℝ) ≤ p) (hb : p ≤ (61/20:ℝ)) (j : Fin 6)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![344,345,350,351,356,357] : Fin 6 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (303/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed344Ordinary151d50To303d100 ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact exclude300Mixed344Ordinary303d100To76d25 lo0.le hi1 ordinary P state.negative chart
    exact exclude300Mixed344Ordinary76d25To153d50 lo1.le (by linarith only [hb]) ordinary P state.negative chart
  ·
    rcases le_or_gt p (303/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed345Ordinary151d50To303d100 ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact exclude300Mixed345Ordinary303d100To76d25 lo0.le hi1 ordinary P state.negative chart
    exact exclude300Mixed345Ordinary76d25To153d50Projection lo1.le (by linarith only [hb]) ordinary P state.negative chart
  ·
    rcases le_or_gt p (303/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed350Ordinary151d50To303d100 ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact exclude300Mixed350Ordinary303d100To76d25 lo0.le hi1 ordinary P state.negative chart
    exact exclude300Mixed350Ordinary76d25To61d20 lo1.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (303/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed351Ordinary151d50To303d100 ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact exclude300Mixed351Ordinary303d100To76d25 lo0.le hi1 ordinary P state.negative chart
    exact exclude300Mixed351Ordinary76d25To153d50 lo1.le (by linarith only [hb]) ordinary P state.negative chart
  ·
    rcases le_or_gt p (303/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed356Ordinary151d50To303d100 ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact exclude300Mixed356Ordinary303d100To76d25 lo0.le hi1 ordinary P state.negative chart
    exact exclude300Mixed356Ordinary76d25To153d50Projection lo1.le (by linarith only [hb]) ordinary P state.negative chart
  ·
    rcases le_or_gt p (303/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed357Ordinary151d50To303d100 ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi1 | lo1
    · exact exclude300Mixed357Ordinary303d100To76d25 lo0.le hi1 ordinary P state.negative chart
    exact exclude300Mixed357Ordinary76d25To61d20Projection lo1.le hb ordinary P state.negative chart

#print axioms solution
