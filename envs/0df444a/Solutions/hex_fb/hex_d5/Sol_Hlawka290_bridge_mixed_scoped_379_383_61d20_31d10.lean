-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_379_383_61d20_31d10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T12:40:03.527003+00:00
-- url     : https://prove2.me/submissions/0b591b19-b8d5-4c29-b66c-ada4734d6d41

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
    (55517/50000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    scalarEnvelope (61/20 : ℝ) (821631/1000000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/(61/20 : ℝ))≤1 := by
  let v0 : ℝ := (61/20 : ℝ)
  have h0 : (⟨(61/20:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61/20:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86099/100000 : ℝ)
  have h8 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v10 : ℝ := (13901/100000 : ℝ)
  have h10 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v12 : ℝ := (113901/100000 : ℝ)
  have h12 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (821631/1000000 : ℝ)
  have h16 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(316748255567/500000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(24338310767/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(82821193907309/10000000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2746213485431/5000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(1316748255567/500000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(24338310767/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(82869870528843/10000000000000:ℚ), (20717467632213/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7746213485431/5000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7746213485431/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2747322133143/2000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1316748255567/500000000000:ℚ) (13736610665715,13736610665718)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13736610665715,13736610665718)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20003853215837/10000000000000:ℚ), (125024082599/62500000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82869870528843/10000000000000:ℚ) (20003853215837,20003853215840)) (right:=powerIntervalFromScaled (20717467632213/2500000000000:ℚ) (20003853215837,20003853215840)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9196781937567/10000000000000:ℚ), (9196781937571/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7746213485431/10000000000000:ℚ) (9196781937567,9196781937570)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9196781937571)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(291248746909/200000000000:ℚ), (14562437345457/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14336171848731/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16329043097423/10000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5443014365807/10000000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(396241438173/1000000000000:ℚ), (3962414381733/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5437562654543/10000000000000:ℚ), (108751253091/200000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(803218062429/10000000000000:ℚ), (803218062433/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6037585618267/10000000000000:ℚ), (603758561827/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1387934724121/1250000000000:ℚ), (11103477792989/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(803218062429/5000000000000:ℚ), (803218062433/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(138792477677/125000000000:ℚ), (1387924776777/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1387934724121/1250000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(1387924776777/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7168085924367/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86099/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using ((by norm_num : (55517/50000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (1387924776777/1250000000000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86099/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) := by
  have hpI : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86099/100000 : ℝ)
  have h6 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v8 : ℝ := (13901/100000 : ℝ)
  have h8 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v10 : ℝ := (113901/100000 : ℝ)
  have h10 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(50/153:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (821631/1000000 : ℝ)
  have h14 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (20/61 : ℝ)
  have h18 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (20/61:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (10/9333:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3162745254957/5000000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(23862772047/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(82821193907309/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5481646928103/10000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13162745254957/5000000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(23862772047/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(82868919451403/10000000000000:ℚ), (83445937488831/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15481646928103/10000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7740823464051/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6860376274679/5000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13162745254957/5000000000000:ℚ) (13720752549358,13734990123056)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13722366121467,13736610665718)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19958504610813/10000000000000:ℚ), (80197357089/40000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82868919451403/10000000000000:ℚ) (19958504610813,20003777943621)) (right:=powerIntervalFromScaled (83445937488831/10000000000000:ℚ) (20003814098512,20049339272250)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4597341647059/5000000000000:ℚ), (919929881777/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7740823464051/10000000000000:ℚ) (9194683294118,9197206459393)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9199298817770)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14529424394783/10000000000000:ℚ), (7306209772433/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14319306287399/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1630983305441/1000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(679576377267/1250000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3957752862359/10000000000000:ℚ), (3966994045137/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2693790227567/5000000000000:ℚ), (5470575605217/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(80070118223/1000000000000:ℚ), (402658352941/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-748361945119/5000000000000:ℚ), (-1496723890237/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86099, 50000, -1⟩ ⟨86099, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-474084681299/5000000000000:ℚ), (-189350255273/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-58027964991/200000000000:ℚ), (-2887591392913/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1102125048139/10000000000000:ℚ), (-1096485748397/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2419881494269/2500000000000:ℚ), (4841562175693/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13162745254957, 10000000000000, 1⟩ ⟨26334965111343, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-431409975981/400000000000:ℚ), (-10776011725473/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4933023514983/2500000000000:ℚ), (-19732094059931/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13901, 12500, -3⟩ ⟨13901, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-24012291869/5000000000000:ℚ), (-2942890391/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-24012291869/2500000000000:ℚ), (-2942890391/312500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(1793977407733/312500000000:ℚ), (5780657623659/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(2865561393999/500000000000:ℚ), (28856201872039/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(174799245033939/10000000000000:ℚ), (176599955456879/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20947603957033/10000000000000:ℚ), (21310758801489/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(10573374913507/5000000000000:ℚ), (2652017342437/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨82868919451403, 80000000000000, 3⟩ ⟨83445937488831, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-268534782463/10000000000000:ℚ), (6560358979/400000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(50218371789/2500000000000:ℚ), (210111161209/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(19875190469/2500000000000:ℚ), (41675486267/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(8566335017/2000000000000:ℚ), (22798889851/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6033005954863/10000000000000:ℚ), (6042247137641/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753122077889/2000000000000:ℚ), (4414592508449/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(1050747694301/1000000000000:ℚ), (5474629187/5000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(184208898117/200000000000:ℚ), (9667302798187/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1850655316187/2000000000000:ℚ), (9712900577889/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(1451301158027/5000000000000:ℚ), (74817993631/250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30919288702701/10000000000000:ℚ), (6692546563591/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-491159724559/2500000000000:ℚ), (-392927779647/2000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨821631, 500000, -1⟩ ⟨821631, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1079063567269/10000000000000:ℚ), (-538472839067/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6671665173421/10000000000000:ℚ), (3342392735221/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7740823464051/5000000000000:ℚ), (7746213485433/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-66650178821/312500000000:ℚ), (-265023382431/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2560770203473/10000000000000:ℚ), (-79806547359/312500000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7740823464051, 5000000000000, -1⟩ ⟨7746213485433, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(6578184269/156250000000:ℚ), (17623325761/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(205005808061/1250000000000:ℚ), (1640869730827/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(32056119161/5000000000000:ℚ), (32426749839/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(32056119161/2500000000000:ℚ), (32426749839/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(53232731157/100000000000:ℚ), (5638077564217/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (821631/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7306209772433/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(919929881777/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30919288702701/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5638077564217/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(821631/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7306209772433/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (919929881777/1000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5638077564217/10000000000000 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary61d20To153d50 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    1<affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p ∧ affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (61/20 : ℝ) (153/50 : ℝ),
      0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86099/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86099/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86099/100000 : ℝ) := by
    intro x hx
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(61/20 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))).trans localReplay88_anchorFacts.2.2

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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase364

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase364

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase370

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase370

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[850205483697970246157918383982568536052196459038853864982751186632882256303800617754626838399448776949154846677285363758376172734277013283291891390376082217410580769934049035147765564144384201374083922034711329259517571791866082432675454629465019754803238786998843989762528905622564781931050576845350512717072008714198041300442412352967889930258053250550090337948779796170859070419881335380399784528712611723914211,
  378546272297166239422968845839868902268583873066606685597128733523836039703717798020791132388337473415950424529326874579301493080169291541045826020162089887007565924999093951681007722419168601495182058811525026357256550355475972734173226527016112610746044226430137941113058085637843143464249612459416743531307429121058090553880390552252951953374882590466461848579193055538845692134076122806811619755693924706858602,
  1682514294536427166555888319307018400284892368012656343210843659290905237926074879495040130919812127611212696424908239730742358859661073901653504025717859831378364909922172116647580]

private def localReplay425_model : ClippedChartReplay 64 39 10 1 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay425_tree : ClippedChartTree 39 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3178694314265849576343034616992126209642589040507724269067964240367080439038606330865185520322279627926174201434268503623767591599270968267303022801994776481542355933720656040727127293781393435568150479336297883448486674623097582054846207382642944 (-915278964832159967547/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3073701738572508181391680355622413399667149339612016607632970133353775469593385388963003810111087420859536596037164947600482120626276743794360652092005980070507629779604818825450257817395445154770685553524171297213979196534054541018965774975926400 (-442523598936365451/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2842068539719372883628939763582937708999107196714456412874620624661190321927895607145194949456877769576513680745704412480518214293178404688937293565156551496966980278792916437244908687143287844587737808745312948575929756237111378949595799904243842 (-818350337633394441/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3042801222001013393006533417455416026710560067121260919719022563074700801180379675208368843224267470525417266678338244947607546244656902809832633662826433074707152877465742414315130764716244588257401989252370246431784738856889779426816867083587714 (-876149657339220237/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3177131368148486473403404384902619956541506461026129710173497988997874739610879726046026905735368314989415304127339942232361694753603769234184771014162218348177405747459858857380764512846571202551681908287229684603903503504588460224624113336893697 (-457414461191957647251/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3167109628972113731305614426927348373842787822747390655962774540445529127724008311790799078096491695137699231965377038277921913435962352682644548938605462963047582624298584179829868156088328451535207295085005892121738824638044547339844638213828865 (-1823886474820121212959/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3131442133254393747555208204796160635871777063919675964561874157164933850146076073293774844290990626519586646432734543682957459810231145003238764518139453727522702366273170843189468154500024981644733153644638915448005733797862876807625305500483845 (-90167309086875558969/25000000000000000000:ℚ) true))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay425_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤39) (j : Fin n) :
    Fin 39 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay425_supportThrough32 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough39 : ∀ j : Fin 7,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 7,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_support_checked : ∀ j,((localReplay425_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay425_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay425_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h39 : j.val<39
  · let offset : Fin 7 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay425_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay425_supportThrough39 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay425_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay425_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay425_model,asRow,Row.eval]
    simp
  exact localReplay425_tree.sound ⟨hCore,localReplay425_cap_checked,bank⟩ ranges localReplay425_tree_checked

theorem exclude300Mixed379Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(61/20 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase379
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
    (111379/100000 : ℝ)<cyclicRatio (153/50 : ℝ) (10729/12500 : ℝ) ∧
    scalarEnvelope (153/50 : ℝ) (204449/250000 : ℝ)<cyclicRatio (153/50 : ℝ) (10729/12500 : ℝ) ∧
    (698357/1000000 : ℝ)*(3:ℝ)^(1/(153/50 : ℝ))≤1 := by
  let v0 : ℝ := (153/50 : ℝ)
  have h0 : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153/50:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (10729/12500 : ℝ)
  have h8 : (⟨(10729/12500:ℚ), (10729/12500:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10729/12500:ℚ)
  let v10 : ℝ := (1771/12500 : ℝ)
  have h10 : (⟨(1771/12500:ℚ), (1771/12500:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/12500:ℚ)
  let v12 : ℝ := (14271/12500 : ℝ)
  have h12 : (⟨(14271/12500:ℚ), (14271/12500:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14271/12500:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (204449/250000 : ℝ)
  have h16 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (204449/250000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(3132828746077/5000000000000:ℚ), (6265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10729/12500:ℚ) (6265657492154,6265657492157)) (right:=powerIntervalFromScaled (10729/12500:ℚ) (6265657492154,6265657492157)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(2529322209/1000000000000:ℚ), (25293222093/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/12500:ℚ) (25293222090,25293222093)) (right:=powerIntervalFromScaled (1771/12500:ℚ) (25293222090,25293222093)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(5403730046987/10000000000000:ℚ), (540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (5403730046987,5403730046990)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (5403730046987,5403730046990)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(13132828746077/5000000000000:ℚ), (26265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(2529322209/500000000000:ℚ), (25293222093/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(20861961827867/2500000000000:ℚ), (83447847311477/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(15403730046987/10000000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7701865023493/10000000000000:ℚ), (1540373004699/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13710553645793/10000000000000:ℚ), (3427638411449/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13132828746077/5000000000000:ℚ) (13710553645793,13710553645796)) (right:=powerIntervalFromScaled (26265657492157/10000000000000:ℚ) (13710553645793,13710553645796)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20003963713767/10000000000000:ℚ), (20003963713771/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20861961827867/2500000000000:ℚ) (20003963713767,20003963713770)) (right:=powerIntervalFromScaled (83447847311477/10000000000000:ℚ) (20003963713768,20003963713771)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9182053897031/10000000000000:ℚ), (1836410779407/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7701865023493/10000000000000:ℚ) (9182053897031,9182053897034)) (right:=powerIntervalFromScaled (1540373004699/2000000000000:ℚ) (9182053897032,9182053897035)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7295096985343/5000000000000:ℚ), (14590193970693/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16348065602197/10000000000000:ℚ), (8174032801101/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1362338800183/2500000000000:ℚ), (2724677600367/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3974569766847/10000000000000:ℚ), (79491395337/200000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5409806029307/10000000000000:ℚ), (2704903014657/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(163589220593/2000000000000:ℚ), (817946102969/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(120508604663/200000000000:ℚ), (6025430233153/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2227595666277/2000000000000:ℚ), (5568989165703/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(45551/250000:ℚ), (45551/250000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(163589220593/1000000000000:ℚ), (817946102969/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(1392237209599/1250000000000:ℚ), (696118604803/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2227595666277/2000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(696118604803/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7159653143701/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(10729/12500 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num] using ((by norm_num : (111379/100000 : ℝ)<(2227595666277/2000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (696118604803/625000000000 : ℝ)<(2227595666277/2000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(698357/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (153/50 : ℝ)≤p) (hb : p≤(307/100 : ℝ)) :
    0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (10729/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (10729/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (10729/12500 : ℝ) := by
  have hpI : (⟨(153/50:ℚ), (307/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (10729/12500 : ℝ)
  have h6 : (⟨(10729/12500:ℚ), (10729/12500:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10729/12500:ℚ)
  let v8 : ℝ := (1771/12500 : ℝ)
  have h8 : (⟨(1771/12500:ℚ), (1771/12500:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/12500:ℚ)
  let v10 : ℝ := (14271/12500 : ℝ)
  have h10 : (⟨(14271/12500:ℚ), (14271/12500:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14271/12500:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/307:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (204449/250000 : ℝ)
  have h14 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (204449/250000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (50/153 : ℝ)
  have h18 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50/153:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/46971:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3128046118271/5000000000000:ℚ), (6265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10729/12500:ℚ) (6256092236542,6265657492157)) (right:=powerIntervalFromScaled (10729/12500:ℚ) (6256092236542,6265657492157)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(12401872073/5000000000000:ℚ), (25293222093/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/12500:ℚ) (24803744146,25293222093)) (right:=powerIntervalFromScaled (1771/12500:ℚ) (24803744146,25293222093)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(10424657608411/1250000000000:ℚ), (83977334689847/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83977334689847)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83977334689847)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5392871780669/10000000000000:ℚ), (540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (5392871780669,5403730046990)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (5392871780669,5403730046990)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13128046118271/5000000000000:ℚ), (26265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(12401872073/2500000000000:ℚ), (25293222093/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(4172343417779/500000000000:ℚ), (84027921134033/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15392871780669/10000000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(3848217945167/5000000000000:ℚ), (1540373004699/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13694842198259/10000000000000:ℚ), (3427638411449/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13128046118271/5000000000000:ℚ) (13694842198259,13708921739893)) (right:=powerIntervalFromScaled (26265657492157/10000000000000:ℚ) (13696467117628,13710553645796)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(798350415723/400000000000:ℚ), (5012325088343/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4172343417779/500000000000:ℚ) (19958760393075,20003887022782)) (right:=powerIntervalFromScaled (84027921134033/10000000000000:ℚ) (20003923516734,20049300353372)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4589969093667/5000000000000:ℚ), (4592303254581/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3848217945167/5000000000000:ℚ) (9179938187334,9182497103983)) (right:=powerIntervalFromScaled (1540373004699/2000000000000:ℚ) (9182053897032,9184606509162)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14557224243963/10000000000000:ℚ), (3660009378553/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(2860514049447/2000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14302570247235,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14302570247235,14319306287402)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16328958399863/10000000000000:ℚ), (8174032801101/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5442986133287/10000000000000:ℚ), (2724677600367/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(1984962195511/5000000000000:ℚ), (3979129603573/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(1339990621447/2500000000000:ℚ), (5442775756037/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(407696745419/5000000000000:ℚ), (410030906333/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1527782886537/10000000000000:ℚ), (-190972860817/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨10729, 6250, -1⟩ ⟨10729, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-478628214471/5000000000000:ℚ), (-955795065557/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-734694309213/2500000000000:ℚ), (-731183225151/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1119274418439/10000000000000:ℚ), (-556759887217/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(386125181727/400000000000:ℚ), (9656771941143/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13128046118271, 10000000000000, 1⟩ ⟨26265657492157, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-5388023179791/5000000000000:ℚ), (-10766649317609/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4885460713769/2500000000000:ℚ), (-781673714203/400000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3542, 3125, -3⟩ ⟨3542, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-6178452143/1250000000000:ℚ), (-48471087031/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-6178452143/625000000000:ℚ), (-48471087031/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(57806576236579/10000000000000:ℚ), (58208652771211/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(57707721002291/10000000000000:ℚ), (58111710597149/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(17658562626701/1000000000000:ℚ), (2787546117707/156250000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(4203022611623/2000000000000:ℚ), (21379226692253/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(10608125146073/5000000000000:ℚ), (21285640450713/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨4172343417779, 4000000000000, 3⟩ ⟨84027921134033, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-135263696299/5000000000000:ℚ), (162976400107/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(210076527099/10000000000000:ℚ), (219473569073/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(83398792891/10000000000000:ℚ), (87331377591/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(357611521/80000000000:ℚ), (4753251047/1000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6020870396427/10000000000000:ℚ), (3015037804489/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(4382358025231/5000000000000:ℚ), (4414026656449/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10496121925011/10000000000000:ℚ), (10939022759689/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(73596422643/80000000000:ℚ), (4828513805677/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(18488508541/20000000000:ℚ), (303267503807/312500000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(574583956981/2000000000000:ℚ), (2962380793051/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15602744745349/5000000000000:ℚ), (33779432940711/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-40228472447/200000000000:ℚ), (-2011423622349/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨204449, 125000, -1⟩ ⟨204449, 125000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-271729756633/2500000000000:ℚ), (-1084734969193/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-1668420705727/5000000000000:ℚ), (-331928900573/1000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(103/50:ℚ), (207/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6594397356639/10000000000000:ℚ), (6607674832097/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (6594397356639,6607674832097)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (6594397356639,6607674832097)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-1668420705727/5000000000000:ℚ), (-331928900573/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(3848217945167/2500000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2167783542279/10000000000000:ℚ), (-269357567583/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2618277426777/10000000000000:ℚ), (-163201614137/625000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨3848217945167, 2500000000000, -1⟩ ⟨1540373004699, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(443442283913/10000000000000:ℚ), (463416886113/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(45551/250000:ℚ), (45551/250000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(334524291497/2000000000000:ℚ), (418368011099/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(37085553961/5000000000000:ℚ), (38775760191/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(37085553961/5000000000000:ℚ), (38775760191/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(6648665449/1000000000000:ℚ), (3362506883/500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(6648665449/500000000000:ℚ), (3362506883/250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1102913845277/2000000000000:ℚ), (2916055897867/5000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (204449/250000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3660009378553/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4592303254581/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15602744745349/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(2916055897867/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(204449/250000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3660009378553/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4592303254581/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15602744745349/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (2916055897867/5000000000000 : ℝ)≤(15602744745349/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary153d50To307d100 (p : ℝ) (ha : (153/50 : ℝ)≤p) (hb : p≤(307/100 : ℝ)) :
    1<affineFrameK (153/50 : ℝ) (111379/100000 : ℝ) (0 : ℝ) p ∧ affineFrameK (153/50 : ℝ) (111379/100000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (698357/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (153/50 : ℝ) (307/100 : ℝ),
      0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (10729/12500 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (10729/12500 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (10729/12500 : ℝ) := by
    intro x hx
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(153/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(698357/1000000 : ℝ))).trans localReplay426_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP307D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232605347526, 10232605347529), (10466945952484, 10466945952487), (10703008173521, 10703008173524),
  (10940778679286, 10940778679289), (11180244436910, 11180244436913), (11421392701080, 11421392701083), (11664211003662, 11664211003665),
  (11908687143839, 11908687143842), (12154809178737, 12154809178740), (12402565414495, 12402565414498), (12651944397772, 12651944397775),
  (12902934907646, 12902934907649), (13155525947891, 13155525947894), (13409706739609, 13409706739612), (13665466714196, 13665466714199),
  (13922795506618, 13922795506621), (14181682948987, 14181682948990), (14442119064417, 14442119064420), (14704094061144, 14704094061147),
  (14967598326894, 14967598326897), (15232622423489, 15232622423492), (15499157081676, 15499157081679), (15767193196172, 15767193196175),
  (16036721820901, 16036721820904), (16307734164434, 16307734164437), (16580221585599, 16580221585602), (16854175589267, 16854175589270),
  (17129587822305, 17129587822308), (17406450069678, 17406450069681), (17684754250702, 17684754250705), (17964492415438, 17964492415441),
  (18245656741217, 18245656741220), (18528239529296, 18528239529299), (18812233201637, 18812233201640), (19097630297792, 19097630297795),
  (19384423471913, 19384423471916), (19672605489855, 19672605489858), (19962169226390, 19962169226393), (20253107662511, 20253107662514),
  (20545413882828, 20545413882831), (20839081073057, 20839081073060), (21134102517591, 21134102517594), (21430471597148, 21430471597151),
  (21728181786506, 21728181786509), (22027226652299, 22027226652302), (22327599850895, 22327599850898), (22629295126339, 22629295126342),
  (22932306308357, 22932306308360), (23236627310429, 23236627310432), (23542252127920, 23542252127923), (23849174836264, 23849174836267),
  (24157389589214, 24157389589217), (24466890617132, 24466890617135), (24777672225345, 24777672225348), (25089728792536, 25089728792539),
  (25403054769193, 25403054769196), (25717644676100, 25717644676103), (26033493102867, 26033493102870), (26350594706516, 26350594706519),
  (26668944210090, 26668944210093), (26988536401316, 26988536401319), (27309366131295, 27309366131298), (27631428313240, 27631428313243),
  (27954717921237, 27954717921240)
]

def supportGrid310SharedP307D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP307D100N64[i.val]!⟩

theorem supportGridValid310SharedP307D100N64 : supportGrid310SharedP307D100N64.Valid (307/207:ℚ) (307/207:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase364

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase364

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase370

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase370

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[894189416470585853969949140831700489820788363451275964278135987433157340205751305271238644310478979363006145128269836866978451049279888621349415210393378176793256000195462391484103313374669916537262162763947892497572082187715293197238208988209695855182706023645967301311699795196768346198364584218222690098631481362318656707444260257620112278588533881119768342650009482892409253022174404886017446910349569197118117,
  818904213015019491850394126504997223219737467108821845357347274978521209426843889055553232296877782646927427354044229697016987047830643352591637135300377858124679786781812444022390956481679487322712337131807521998090317331537924946050124493199536337558835985177610588916655063753255279757516397310684349751932083464865255152881147485660053874201147642066062155607340392317958868019605819559934616756948709984274857,
  47276881931635284821925228250264160589841252287579399045958312648631984653865]

private def localReplay428_model : ClippedChartReplay 64 35 10 1 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP307D100N64 (by decide) (307/207:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2145551285221/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 35 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3197136323089724331524371072492691732876886000391554420490504310940430456310612272285665464074405106616278043465862375528454149860694505022640103202889233795666127071215448894611035743421325239133730486425792006065910723356268513360395484622819458 (-920589198593014956669/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3094019178549494273079796303233685306469639113573996976554553347665719573639611293484331713110461020174566900340058111383532886546958355054997493830984107995321338313364339758255168847285184603722587229292549232832655939777690890783808606090518656 (-1781794906823650011/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2857977276091243567849313433113591200533999165130557702871916028434837208485349551986160483990986021031631738060789039183361758651822391345766795455513463495615142679415061716065895485935046618572356315712285297340206148725936319599621828091941124 (-32917244681523194547/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3060415771908857933284811899114553271890611202400307469513633133263663606050294975716810074028943827547030778919638878846348621731803949191048839873373279316612725528240219378873854808472399462520142337014485133962590461150775334529601390564765826 (-110152702343786859/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3193539971180440857820593047533373453962080318024165800810034505795795293180219077709794807800546301882109094221374492825278922430334877432122116534468309759176698923131049162158308424184342495531519317367394597195868432682506528032168054038335745 (-1839107268144648469269/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3183684984458752740305377625263992805406629373132772718563400622273342022521624878677735853227194185492190247043484524889618326004180231581846929160941761919095944958833830743520374162623513195450633008305385702654850395696644758560257095249731841 (-916715990193451734267/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3146315842714079471713936458441821401067403684919977933735846631009319501527525013288625271188404860179702016422129234572904313707135943917457991776038685696981076933787320090810890722858548237802179376309251746136541500772293392120815240507261189 (-226488959317130043363/62500000000000000000:ℚ) true))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤35) (j : Fin n) :
    Fin 35 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough35 : ∀ j : Fin 3,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 3,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay428_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay428_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h35 : j.val<35
  · let offset : Fin 3 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay428_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay428_supportThrough35 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (153/50:ℚ) (307/100:ℚ) (307/207:ℚ) supportGrid310SharedP307D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP307D100N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed379Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(153/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(307/100 : ℝ))≤(((10487656032001/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(307/100 : ℝ)=(72100/1663633 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10487656032001/10000000000000:ℚ)) (p:=(72100/1663633:ℚ)) ⟨3, 2, 1⟩ ⟨10487656032001, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(307/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay429_anchorFacts :
    (4469/4000 : ℝ)<cyclicRatio (307/100 : ℝ) (21393/25000 : ℝ) ∧
    scalarEnvelope (307/100 : ℝ) (407011/500000 : ℝ)<cyclicRatio (307/100 : ℝ) (21393/25000 : ℝ) ∧
    (27967/40000 : ℝ)*(3:ℝ)^(1/(307/100 : ℝ))≤1 := by
  let v0 : ℝ := (307/100 : ℝ)
  have h0 : (⟨(307/100:ℚ), (307/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (307/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21393/25000 : ℝ)
  have h8 : (⟨(21393/25000:ℚ), (21393/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21393/25000:ℚ)
  let v10 : ℝ := (3607/25000 : ℝ)
  have h10 : (⟨(3607/25000:ℚ), (3607/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3607/25000:ℚ)
  let v12 : ℝ := (28607/25000 : ℝ)
  have h12 : (⟨(28607/25000:ℚ), (28607/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28607/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/307:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (407011/500000 : ℝ)
  have h16 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407011/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6198095524471/10000000000000:ℚ), (3099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21393/25000:ℚ) (6198095524471,6198095524474)) (right:=powerIntervalFromScaled (21393/25000:ℚ) (6198095524471,6198095524474)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(26227858397/10000000000000:ℚ), (32784823/12500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3607/25000:ℚ) (26227858397,26227858400)) (right:=powerIntervalFromScaled (3607/25000:ℚ) (26227858397,26227858400)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(20994333672461/2500000000000:ℚ), (83977334689847/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83977334689844,83977334689847)) (right:=powerIntervalFromScaled (2:ℚ) (83977334689844,83977334689847)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(1329208059469/2500000000000:ℚ), (5316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (5316832237876,5316832237879)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (5316832237876,5316832237879)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26198095524471/10000000000000:ℚ), (13099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(26227858397/5000000000000:ℚ), (32784823/6250000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(42014895203319/5000000000000:ℚ), (84029790406647/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(3829208059469/2500000000000:ℚ), (15316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(3829208059469/5000000000000:ℚ), (382920805947/500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(342124532979/250000000000:ℚ), (13684981319163/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26198095524471/10000000000000:ℚ) (13684981319160,13684981319163)) (right:=powerIntervalFromScaled (13099047762237/5000000000000:ℚ) (13684981319160,13684981319163)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5001017117047/2500000000000:ℚ), (20004068468191/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42014895203319/5000000000000:ℚ) (20004068468188,20004068468191)) (right:=powerIntervalFromScaled (84029790406647/10000000000000:ℚ) (20004068468188,20004068468191)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(916769692577/1000000000000:ℚ), (4583848462887/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3829208059469/5000000000000:ℚ) (9167696925770,9167696925773)) (right:=powerIntervalFromScaled (382920805947/500000000000:ℚ) (9167696925771,9167696925774)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(2923506872483/2000000000000:ℚ), (14617534362421/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(2860514049447/2000000000000:ℚ), (7151285123619/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14302570247235,14302570247238)) (right:=powerIntervalFromScaled (3:ℚ) (14302570247235,14302570247238)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(8183072541253/5000000000000:ℚ), (1636614508251/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(681922711771/1250000000000:ℚ), (545538169417/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(199320027077/500000000000:ℚ), (3986400541543/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5382465637579/10000000000000:ℚ), (1076493127517/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(416151537113/5000000000000:ℚ), (83230307423/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6013599458457/10000000000000:ℚ), (300679972923/500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2234514760843/2000000000000:ℚ), (5586286902117/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(92989/500000:ℚ), (92989/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(416151537113/2500000000000:ℚ), (83230307423/500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(5586246337371/5000000000000:ℚ), (2793123168699/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2234514760843/2000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2793123168699/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7151285123619/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21393/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num] using ((by norm_num : (4469/4000 : ℝ)<(2234514760843/2000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2793123168699/2500000000000 : ℝ)<(2234514760843/2000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay429_rateCell0 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
    0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21393/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21393/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21393/25000 : ℝ) := by
  have hpI : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21393/25000 : ℝ)
  have h6 : (⟨(21393/25000:ℚ), (21393/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21393/25000:ℚ)
  let v8 : ℝ := (3607/25000 : ℝ)
  have h8 : (⟨(3607/25000:ℚ), (3607/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3607/25000:ℚ)
  let v10 : ℝ := (28607/25000 : ℝ)
  have h10 : (⟨(28607/25000:ℚ), (28607/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28607/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(25/77:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (407011/500000 : ℝ)
  have h14 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407011/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/307 : ℝ)
  have h18 : (⟨(100/307:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/307:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23639:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3094222831991/5000000000000:ℚ), (3099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21393/25000:ℚ) (6188445663982,6198095524474)) (right:=powerIntervalFromScaled (21393/25000:ℚ) (6188445663982,6198095524474)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(25724970867/10000000000000:ℚ), (32784823/12500000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3607/25000:ℚ) (25724970867,26227858400)) (right:=powerIntervalFromScaled (3607/25000:ℚ) (25724970867,26227858400)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(20994333672461/2500000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83977334689844,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (83977334689844,84561443244912)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5305903152691/10000000000000:ℚ), (5316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (5305903152691,5316832237879)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (5305903152691,5316832237879)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13094222831991/5000000000000:ℚ), (13099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(25724970867/5000000000000:ℚ), (32784823/6250000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(42014392315789/5000000000000:ℚ), (5288368685107/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15305903152691/10000000000000:ℚ), (15316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1530590315269/2000000000000:ℚ), (382920805947/500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(854338400653/625000000000:ℚ), (13684981319163/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13094222831991/5000000000000:ℚ) (13669414410448,13683339175739)) (right:=powerIntervalFromScaled (13099047762237/5000000000000:ℚ) (13671049556227,13684981319163)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19959009629047/10000000000000:ℚ), (20049256687283/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42014392315789/5000000000000:ℚ) (19959009629047,20003990476328)) (right:=powerIntervalFromScaled (5288368685107/625000000000:ℚ) (20004027251691,20049256687283)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(3580299079/3906250000:ℚ), (4585141930439/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1530590315269/2000000000000:ℚ) (9165565642240,9168158896845)) (right:=powerIntervalFromScaled (382920805947/500000000000:ℚ) (9167696925771,9170283860878)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14584608603811/10000000000000:ℚ), (3666809726677/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14285962253249/10000000000000:ℚ), (7151285123619/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14302570247238)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14302570247238)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16347140887147/10000000000000:ℚ), (1636614508251/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2724523481191/5000000000000:ℚ), (545538169417/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(1990885787601/5000000000000:ℚ), (3990940306851/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(1333190273323/2500000000000:ℚ), (5415391396189/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(414858069561/5000000000000:ℚ), (325950921/3906250000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-77906029577/500000000000:ℚ), (-1558120591539/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21393, 12500, -1⟩ ⟨21393, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-482869013251/5000000000000:ℚ), (-964234461867/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2974473121627/10000000000000:ℚ), (-2960199797931/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1135795976513/10000000000000:ℚ), (-1129929385579/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(96273321531/100000000000:ℚ), (4815508126127/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13094222831991, 10000000000000, 1⟩ ⟨13099047762237, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10766812228767/10000000000000:ℚ), (-10757261538679/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4839998557367/2500000000000:ℚ), (-19359994229467/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3607, 3125, -3⟩ ⟨3607, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-6347139841/1250000000000:ℚ), (-49803528753/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-6347139841/625000000000:ℚ), (-49803528753/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(18190203991/3125000000:ℚ), (3663345373081/625000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(3631693658359/625000000000:ℚ), (5851391891179/1000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(89194396249297/5000000000000:ℚ), (90111435124157/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(527067050117/250000000000:ℚ), (4289550801871/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(21285743213353/10000000000000:ℚ), (5338783626129/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨42014392315789, 40000000000000, 3⟩ ⟨5288368685107, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-68113124959/2500000000000:ℚ), (81005398001/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(109655328957/5000000000000:ℚ), (228861348003/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(43662247191/5000000000000:ℚ), (91337197843/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(46568066613/10000000000000:ℚ), (3091416721/625000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6009059693149/10000000000000:ℚ), (3009114212399/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8763978370151/10000000000000:ℚ), (4413539705083/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10484809038843/10000000000000:ℚ), (10928823024769/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4594431981579/5000000000000:ℚ), (9646958869929/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9235432029771/10000000000000:ℚ), (1939284307493/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(710958521953/2500000000000:ℚ), (183290399837/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(31491802209717/10000000000000:ℚ), (17048149150159/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1028839431589/5000000000000:ℚ), (-2057678863177/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨407011, 250000, -1⟩ ⟨407011, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-218806666299/2000000000000:ℚ), (-218356895347/2000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-673924532201/2000000000000:ℚ), (-418972292947/1250000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(130362647513/200000000000:ℚ), (1632889601841/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (6518132375650,6531558407364)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (6518132375650,6531558407364)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-673924532201/2000000000000:ℚ), (-418972292947/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1530590315269/1000000000000:ℚ), (382920805947/250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2201518347131/10000000000000:ℚ), (-27353716907/125000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-534987385189/2000000000000:ℚ), (-2667799036063/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1530590315269, 1000000000000, -1⟩ ⟨382920805947, 250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(116570172233/2500000000000:ℚ), (97327914677/2000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(92989/500000:ℚ), (92989/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(426148391753/2500000000000:ℚ), (1705471051879/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(79481906277/10000000000000:ℚ), (82994970511/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(79481906277/10000000000000:ℚ), (82994970511/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(68842887151/10000000000000:ℚ), (34814034871/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(68842887151/5000000000000:ℚ), (34814034871/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1426901294469/2500000000000:ℚ), (15069634269/25000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (407011/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3666809726677/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4585141930439/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (31491802209717/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(15069634269/25000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(407011/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3666809726677/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4585141930439/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(31491802209717/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (15069634269/25000000000 : ℝ)≤(31491802209717/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary307d100To77d25 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
    1<affineFrameK (307/100 : ℝ) (4469/4000 : ℝ) (0 : ℝ) p ∧ affineFrameK (307/100 : ℝ) (4469/4000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (27967/40000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (307/100 : ℝ) (77/25 : ℝ),
      0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21393/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21393/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21393/25000 : ℝ) := by
    intro x hx
    exact localReplay429_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay429_anchorFacts.1 localReplay429_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(307/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))).trans localReplay429_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP77D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232236884674, 10232236884677), (10466197917881, 10466197917884), (10701869484937, 10701869484940),
  (10939238281024, 10939238281027), (11178291299661, 11178291299664), (11419015821777, 11419015821780), (11661399405325, 11661399405328),
  (11905429875426, 11905429875429), (12151095314977, 12151095314980), (12398384055734, 12398384055737), (12647284669808, 12647284669811),
  (12897785961562, 12897785961565), (13149876959892, 13149876959895), (13403546910850, 13403546910853), (13658785270616, 13658785270619),
  (13915581698771, 13915581698774), (14173926051870, 14173926051873), (14433808377302, 14433808377305), (14695218907406, 14695218907409),
  (14958148053841, 14958148053844), (15222586402193, 15222586402196), (15488524706804, 15488524706807), (15755953885814, 15755953885817),
  (16024865016404, 16024865016407), (16295249330233, 16295249330236), (16567098209049, 16567098209052), (16840403180480, 16840403180483),
  (17115155913981, 17115155913984), (17391348216942, 17391348216945), (17668972030942, 17668972030945), (17948019428140, 17948019428143),
  (18228482607807, 18228482607810), (18510353892980, 18510353892983), (18793625727238, 18793625727241), (19078290671598, 19078290671601),
  (19364341401519, 19364341401522), (19651770704007, 19651770704010), (19940571474834, 19940571474837), (20230736715837, 20230736715840),
  (20522259532323, 20522259532326), (20815133130556, 20815133130559), (21109350815325, 21109350815328), (21404905987602, 21404905987605),
  (21701792142269, 21701792142272), (22000002865925, 22000002865928), (22299531834757, 22299531834760), (22600372812490, 22600372812493),
  (22902519648389, 22902519648392), (23205966275336, 23205966275339), (23510706707959, 23510706707962), (23816735040823, 23816735040826),
  (24124045446675, 24124045446678), (24432632174739, 24432632174742), (24742489549073, 24742489549076), (25053611966959, 25053611966962),
  (25365993897360, 25365993897363), (25679629879400, 25679629879403), (25994514520913, 25994514520916), (26310642497010, 26310642497013),
  (26628008548706, 26628008548709), (26946607481576, 26946607481579), (27266434164448, 27266434164451), (27587483528143, 27587483528146),
  (27909750564236, 27909750564239)
]

def supportGrid310SharedP77D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP77D25N64[i.val]!⟩

theorem supportGridValid310SharedP77D25N64 : supportGrid310SharedP77D25N64.Valid (77/52:ℚ) (77/52:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[846856551510000009745258788787392475126296254070411631016658869714277865567658057856933384040118624396490957862485491100330957735589914313283096497137901897855010703725790659387838654960495369660467412011224816505515271501114197046603472904738574765861299099635380770772922373104549660208543793620329393106203291744971917224303182061893799519378516159465042550559908965836974043583318036485196199613253961931745605,
  816560055703267922325089822841658339773778693597355008203511713133770539245842600483166331982224682641406094061041515661731980275647038675456254464858662212287235363055272771141855477928599729805572034179269288513453729585300006069217280959540327010830634246388827872150955886209521527897129064653627897527433976949388066313497887626662124061604319706126899238925372659936703121584679529178209207132534473044258846,
  615218091070829845913050767541526409887993389879413]

private def localReplay431_model : ClippedChartReplay 64 34 13 1 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8109847983/62500000000:ℚ),(-58221417107/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(8109847983/62500000000:ℚ),(152364919903/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8431567820347/10000000000000:ℚ),(64085028191/156250000000:ℚ),(5958582189/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(5958582189/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64085028191/156250000000:ℚ),(-665044446047/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 34 13 1 :=
  .split 0 true
  (.split 2 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3214106341680609550655265484485964824105513636142809980249530475436403331332347689612756632620306239854254261020155530368045912489783093106749882740217605036382151727223933632764223216795330603061240590937933897461102352458911156339945691891339520 (-370190222511326881767/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3114451980385554290756238758724304128621217868759665387857365058284307093819800685064759146431578993509398237327495843217018824161211995931161448485263010555567813562603036654336124147687758866639437079014490654434839986609045508539207601035206786 (-71742471446766087/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2874069096343773278176270264873998644506353133390036988943096957169369336012475639967217616061825412854595937322211276156152601468024298697268660242596739092996217332188217704937931801331496994524422624331249730326730788833659201319699609897304194 (-66205169053817931/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3079424509865664523648629381543012683689401787661308625523237253311720725005105122744707613917212499755411252891023544053462293134760680781680509722589881529416933927802471915605117383490194421770623703328852473427003040249879835047326409495625856 (-35467800690619707/10000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3210855736738443175588233729040008143895086541509841107543585379137329436018600665549789705289937279255875583215051872553299268670772132968439990360417660037426406461121896862801456739808397776148482507193257071275083597167952756010935917037003016 (-9245395718242629/2500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3192789533040497113356498412966885332802516234961688164473871574384123977904101316157515549647353473664681977685382210754450213280191225078031181082294890766117951480368475903562193705244692543138020363249346897711974984727465817981636750581719304 (-229834384260343988823/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3161174471000497080954352573864766041605024225884764411188619709272124719081471238538214927479860161000177706215292635533337678208491895097798770196635718648757665810924962744797545500124470128312952786031784205939742064618887659968885283243196684 (-910234264987947660087/250000000000000000000:ℚ) true))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤34) (j : Fin n) :
    Fin 34 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough34 : ∀ j : Fin 2,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 2,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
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
  by_cases h34 : j.val<34
  · let offset : Fin 2 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay431_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay431_supportThrough34 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed379Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(307/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(77/25 : ℝ))≤(((10499835488609/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(77/25 : ℝ)=(18525/417263 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10499835488609/10000000000000:ℚ)) (p:=(18525/417263:ℚ)) ⟨3, 2, 1⟩ ⟨10499835488609, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(77/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[1006485172799571189025279632576851154874350478966438136700219042557408430411560041441305000373719467047279334647614694231544034709592500351676735298814305601060252881483525216463344431288182758506499210731108267819274137522926115404431439995163785104478739942375540254345818209203924201709532007117093484548832660667355727925168268704343785507380627976111466053576227497618986092997333841512332786356932597089065867,
  509155720221123157902666195054358612544142744615077771753334290600395017524395841517048619064885610731414340426666452141059047854542702754178817530625994828348601204831602256057269387975478505295201789261220391433832218837075839684366324624419211386835742198919451637216826640143118828592061932222155126272680584304115450357478690573769099169480071733020815388762573330551846033492304575786388609016145522017690952,
  3455063778918868414907711016744937600108889888480289]

private def localReplay431_model : ClippedChartReplay 64 34 12 1 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8109847983/62500000000:ℚ),(-58221417107/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(8109847983/62500000000:ℚ),(152364919903/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10720632010019/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 34 12 1 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3215226203448293964047542182930624399035373183976378025873419378180657183393020572876247481712779647289904020312000280832394481204001408368799883899416574540086919318606160200010640400992097835310002369080451852997978293838142432312043493388939392 (-92579801506731297201/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3132901751194978561064138850742735554103611507052762610654296627327054318450913230512911329311397948608663735500488024553889670946192896373690936270734150651471931992007153299404509056626293666123335333777249640104171403642870564946965322872012928 (-72167468568297081/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3028153808281143449507776409529921624844438822363972961846989626178416409919438707941244200003775564349820828497363009689759971031481214333768953160544273190707457279915514993466580954797208770495488345804408422577988594115720934154510000597577856 (-69754563624722331/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2935079032086937250096046501462813430497738894416785953985098241330041539118872282699393795133315320682040877807877185888247828764155996773941796820063476060801256457830424152153584843103952896935075106099184837581398912726650237437545508829945984 (-67610554645552791/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3211352191250516699334705755434650961214239546238130143986937836508629967612329449037534631386050447696277744956558047500277768656017022014664224140760444825008674893124319990006400310826212847350418351992295459884974411390505108082681222732677250 (-73974601757636073/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3047700102807738555630924372920062420376587425889896633275176510480987737926760873347951097046408915710800828965443052583957417119421890016675338562706921563686553765990786423536379395873341287836895698691892021058513747012175587022792824533835904 (-351024091623933/100000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3194294811251788570197997384751509820376158667203562244783129907406785447322358963234636321099432456305738654549668659558126852402622312345223081449528674390512010689444136814572423029349132631489728922875034212151051562065576952942991715013099650 (-73581678753828057/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3191719446958676254899385430318173986345933652094895957783622199966107102245374061466939416377721837802171125917669278924737611873508975937848257814047785879417483017184533516410063368049782647202209428784973013005034405124795576581573886391492738 (-73522355162959899/20000000000000000:ℚ) true))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤34) (j : Fin n) :
    Fin 34 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough34 : ∀ j : Fin 2,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 2,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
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
  by_cases h34 : j.val<34
  · let offset : Fin 2 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay431_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay431_supportThrough34 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed383Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(307/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(77/25 : ℝ))≤(((10499835488609/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(77/25 : ℝ)=(18525/417263 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10499835488609/10000000000000:ℚ)) (p:=(18525/417263:ℚ)) ⟨3, 2, 1⟩ ⟨10499835488609, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(77/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase397
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay432_anchorFacts :
    (14009/12500 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    scalarEnvelope (77/25 : ℝ) (405153/500000 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/(77/25 : ℝ))≤1 := by
  let v0 : ℝ := (77/25 : ℝ)
  have h0 : (⟨(77/25:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (85317/100000 : ℝ)
  have h8 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v10 : ℝ := (14683/100000 : ℝ)
  have h10 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v12 : ℝ := (114683/100000 : ℝ)
  have h12 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (405153/500000 : ℝ)
  have h16 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6131822489527/10000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(27151234473/10000000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(84561443244909/10000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2615827449661/5000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26131822489527/10000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(27151234473/5000000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16923149142771/2000000000000:ℚ), (10576968214233/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7615827449661/5000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7615827449661/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13659811541129/10000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26131822489527/10000000000000:ℚ) (13659811541129,13659811541132)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13659811541129,13659811541132)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20004169004093/10000000000000:ℚ), (312565140689/156250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16923149142771/2000000000000:ℚ) (20004169004093,20004169004096)) (right:=powerIntervalFromScaled (10576968214233/1250000000000:ℚ) (20004169004093,20004169004096)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4576847731527/5000000000000:ℚ), (9153695463057/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7615827449661/10000000000000:ℚ) (9153695463054,9153695463057)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9153695463057)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(2928908490993/2000000000000:ℚ), (14644542454971/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14285962253249/10000000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16383570090893/10000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5461190030297/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(999499519787/2500000000000:ℚ), (3997998079151/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5355457545029/10000000000000:ℚ), (1071091509007/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(846304536943/10000000000000:ℚ), (423152268473/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6002001920849/10000000000000:ℚ), (1500500480213/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(11207262629527/10000000000000:ℚ), (5603631314773/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(846304536943/5000000000000:ℚ), (423152268473/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(2801798757403/2500000000000:ℚ), (11207195029653/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (11207262629527/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11207195029653/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3571490563313/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(85317/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using ((by norm_num : (14009/12500 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11207195029653/10000000000000 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay432_rateCell0 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (85317/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) := by
  have hpI : (⟨(77/25:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (85317/100000 : ℝ)
  have h6 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v8 : ℝ := (14683/100000 : ℝ)
  have h8 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v10 : ℝ := (114683/100000 : ℝ)
  have h10 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/309:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (405153/500000 : ℝ)
  have h14 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/77 : ℝ)
  have h18 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/77:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23793:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(612209309981/1000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(3329413539/1250000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(84561443244909/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5220662027899/10000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(2612209309981/1000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(3329413539/625000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(84614713861533/10000000000000:ℚ), (42601958532611/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15220662027899/10000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7610331013949/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6822193619641/5000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2612209309981/1000000000000:ℚ) (13644387239282,13658160094673)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13646031681008,13659811541132)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19959253816973/10000000000000:ℚ), (20049209782529/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84614713861533/10000000000000:ℚ) (19959253816973,20004089801768)) (right:=powerIntervalFromScaled (42601958532611/5000000000000:ℚ) (20004126812747,20049209782529)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1143943753319/1250000000000:ℚ), (4578157688647/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7610331013949/10000000000000:ℚ) (9151550026552,9154176271075)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9156315377294)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7305830595419/5000000000000:ℚ), (7347053931747/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(1783685106577/1250000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(3272933745241/2000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5454889575401/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3993385676643/10000000000000:ℚ), (4002517617337/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2652946068253/5000000000000:ℚ), (2694169404581/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(421842311353/5000000000000:ℚ), (106056246681/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-99247784217/625000000000:ℚ), (-1587964547471/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨85317, 50000, -1⟩ ⟨85317, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-973711672477/10000000000000:ℚ), (-972166679881/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1504384533977/5000000000000:ℚ), (-2994273374033/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-575905050269/5000000000000:ℚ), (-114583411671/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2400490855483/2500000000000:ℚ), (1200710913903/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨2612209309981, 2000000000000, 1⟩ ⟨2613182248953, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-5378748705881/5000000000000:ℚ), (-5373898769321/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-19184798240073/10000000000000:ℚ), (-2398099780009/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨14683, 12500, -3⟩ ⟨14683, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-2604454777/500000000000:ℚ), (-25549650801/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-2604454777/250000000000:ℚ), (-25549650801/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(14653381492321/2500000000000:ℚ), (7377651910397/1250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(14627336944551/2500000000000:ℚ), (14729754169993/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(45052197789217/2500000000000:ℚ), (91029880770557/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10575147092059/5000000000000:ℚ), (21516324198537/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(5338807703021/2500000000000:ℚ), (5356155786821/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨84614713861533, 80000000000000, 3⟩ ⟨42601958532611, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-137164481583/5000000000000:ℚ), (161093386453/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(228625474919/10000000000000:ℚ), (5958133701/250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(18259793937/2000000000000:ℚ), (95390140419/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(12110562133/2500000000000:ℚ), (12849859891/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(5997482382663/10000000000000:ℚ), (6006614323357/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8763318057349/10000000000000:ℚ), (4413091938091/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(2618367143869/2500000000000:ℚ), (2183718159643/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4589116814527/5000000000000:ℚ), (1204618625673/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4613337938793/5000000000000:ℚ), (2422087111237/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2815249136423/10000000000000:ℚ), (2903419512233/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15889326083797/5000000000000:ℚ), (1376552905333/400000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-105171662439/500000000000:ℚ), (-2103433248779/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨405153, 250000, -1⟩ ⟨405153, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1100443686139/10000000000000:ℚ), (-274532852253/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(52/25:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1610706951417/2500000000000:ℚ), (6456394126817/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7610331013949/5000000000000:ℚ), (7615827449663/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-446809867263/2000000000000:ℚ), (-2220536614117/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2730784248327/10000000000000:ℚ), (-1361782260279/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7610331013949, 5000000000000, -1⟩ ⟨7615827449663, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(489515184243/10000000000000:ℚ), (51024763421/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(108499633171/625000000000:ℚ), (1736898089181/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(71180374259/10000000000000:ℚ), (14397347149/2000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(71180374259/5000000000000:ℚ), (14397347149/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(59024449293/100000000000:ℚ), (622536865039/1000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (405153/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7347053931747/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4578157688647/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15889326083797/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(622536865039/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(405153/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7347053931747/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4578157688647/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (622536865039/1000000000000 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary77d25To309d100 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    1<affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p ∧ affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (77/25 : ℝ) (309/100 : ℝ),
      0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (85317/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (85317/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (85317/100000 : ℝ) := by
    intro x hx
    exact localReplay432_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay432_anchorFacts.1 localReplay432_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(77/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))).trans localReplay432_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP309D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231871960860, 10231871960863), (10465457094198, 10465457094201), (10700741812306, 10700741812309),
  (10937712837191, 10937712837194), (11176357189043, 11176357189046), (11416662175299, 11416662175302), (11658615380261, 11658615380264),
  (11902204655227, 11902204655230), (12147418109107, 12147418109110), (12394244099496, 12394244099499), (12642671224173, 12642671224176),
  (12892688312992, 12892688312995), (13144284420167, 13144284420170), (13397448816893, 13397448816896), (13652170984311, 13652170984314),
  (13908440606789, 13908440606792), (14166247565492, 14166247565495), (14425581932241, 14425581932244), (14686433963630, 14686433963633),
  (14948794095394, 14948794095397), (15212652937021, 15212652937024), (15478001266578, 15478001266581), (15744830025754, 15744830025757),
  (16013130315108, 16013130315111), (16282893389500, 16282893389503), (16554110653709, 16554110653712), (16826773658220, 16826773658223),
  (17100874095177, 17100874095180), (17376403794489, 17376403794492), (17653354720086, 17653354720089), (17931718966312, 17931718966315),
  (18211488754457, 18211488754460), (18492656429414, 18492656429417), (18775214456454, 18775214456457), (19059155418126, 19059155418129),
  (19344472011260, 19344472011263), (19631157044076, 19631157044079), (19919203433402, 19919203433405), (20208604201977, 20208604201980),
  (20499352475855, 20499352475858), (20791441481893, 20791441481896), (21084864545325, 21084864545328), (21379615087415, 21379615087418),
  (21675686623194, 21675686623197), (21973072759257, 21973072759260), (22271767191648, 22271767191651), (22571763703800, 22571763703803),
  (22873056164549, 22873056164552), (23175638526204, 23175638526207), (23479504822681, 23479504822684), (23784649167697, 23784649167700),
  (24091065753011, 24091065753014), (24398748846729, 24398748846732), (24707692791653, 24707692791656), (25017892003683, 25017892003686),
  (25329340970260, 25329340970263), (25642034248867, 25642034248870), (25955966465561, 25955966465564), (26271132313555, 26271132313558),
  (26587526551837, 26587526551840), (26905144003832, 26905144003835), (27223979556100, 27223979556103), (27544028157065, 27544028157068),
  (27865284815790, 27865284815793)
]

def supportGrid310SharedP309D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP309D100N64[i.val]!⟩

theorem supportGridValid310SharedP309D100N64 : supportGrid310SharedP309D100N64.Valid (309/209:ℚ) (309/209:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay434_supportWords : Array ℕ := #[880209883238831283045306113892672704349398773343554757319113295781042762029763104336526924426164185417582815827477885129263540102275537641855182483843469982512709599065878060726490008244238163837062326655809262117432281909537598854439918553624879499235158701245846350667176989758753841233504521363217696577798506976885639282750907900057542605004269304625699512678959713914802336511890032267376655748752260316072075,
  740748596095366533414451688786528696026023645156995267712541150020607290065924448678502867808771200645884216036537410109504691012863936282508014792085423870231837248789804178587162803073130828751645527681706941314211437770853897583275170691221071778711679957253928266691607462660929651831769723534699151824019116789982774458558416287375673688892897489018515136944033142368551750862303720382376714614226779072186809,
  22194951957089872443878376362465161201691497394461662892632294599896809735851746069674245514972059984919864726483066827441961473120112573565246170238400644]

private def localReplay434_model : ClippedChartReplay 64 38 9 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay434_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10713584504463/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2430206376837/2500000000000:ℚ),(324366829731/2500000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay434_tree : ClippedChartTree 38 9 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3231437058177223157622756580692008354303273068845627063970245216844432135967667151201509292116898517798454345127828029990253382688845812961404791673555273696638089420961387590487988015833279410232018497490539765888287675579102854949322075969523968 (-465232909657752382497/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3127512328529604625729234314438267514620894116362108185525249493293474589981918586399464837178166806002313970129417121478020440535942955157669490099020388702507662456132240410348159521258715193368062181054503455096467419580655270075851284092801152 (-112567689453774153/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2890308185946316683916601419785841875500248915247495117991191852642588325666606918426297688782882600138770523115737192627830409612938941258867757008448488302478452443342349890483691112817740048129511730714633004461398787651424080233169832226644098 (-416120269948198047/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3092901244254730842659045685036059483744279431115547472704428182120193619069539977002420131606415459544752015541345222566552399103444906950422222718251222051653317075586628387129266953453615606488427449452420724924584643281125112105241364933296258 (-890575554573019473/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3224466769105696994606327417283535741107842106985274155788947710230783896131506811608125951915137939915105618768932637268350373058504608308568639782921328875570949431084335971601355664465677395067355050574703859839559209332638384237790701822533889 (-928458758755709523561/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3128770890206878423085638816354450671605762588703029883226158085240672374036376992161986911028491927505288026197612898453133054449688102131262764680710626613042070135070970632963726657298516706831889865036667424183810923741472569238586808077164801 (-900903908357263313127/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3209865171938121766406684173314512864836059350837106336008542912359631351737213945374625530218317006054983820313467553163292926994412024338769821519799756738689183071826050860030407020412568517127011438775085703106236544916172656421306238018683137 (-92425432749074015187/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3176012027319429534774227336643882746686598267186819524740362213699686551247532158659638589288681192662946891390142795567614075594517468334028265171290917890313860692501314655985122701028937666473633787440879287796295067355129696500930178450718980 (-57156662696376441/15625000000000000:ℚ) true))

private theorem localReplay434_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay434_model.capPower j) (localReplay434_model.caps j) (77/25:ℚ) := by
  decide +kernel

private def localReplay434_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay434_supportThrough32 : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_supportThrough38 : ∀ j : Fin 6,((localReplay434_model.core.support (localReplay434_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 6,((localReplay434_model.core.support (localReplay434_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_support_checked : ∀ j,((localReplay434_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay434_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay434_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay434_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay434_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay434_tree_checked : localReplay434_tree.check localReplay434_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay434_model.core.parameters p X localReplay434_model.core.orders localReplay434_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay434_model.core.signs i (localReplay434_model.core.orders i 0))
    (bank : ∀ j,(localReplay434_model.bank j).eval (chartPoint p X)≤(localReplay434_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay434_model.core.orders localReplay434_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay434_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay434_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay434_model,asRow,Row.eval]
    simp
  exact localReplay434_tree.sound ⟨hCore,localReplay434_cap_checked,bank⟩ ranges localReplay434_tree_checked

theorem exclude300Mixed379Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay434_model.core.orders,localReplay434_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay434_model.core.parameters.k:ℝ) (localReplay434_model.core.parameters.A:ℝ)
      (localReplay434_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay434_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay434_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay434_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)+(localReplay434_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay434_model.core.signs i (localReplay434_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay434_supportWords : Array ℕ := #[303240488330297986805267171509628425542113505254924674190017728387933846104138653247452445039372054581954180964276433449501966461281029793217008224580220145420048563713890987152447101714741732845127042783521526269941679175496167015812807575344420791319572955630424710827795019163363450751822721047285745922991161908337335551092150048628618907938256284259742101395988811920034969304483322172823455433814177547662127,
  509174446398403730317592282669463508205250519881978277991250912865226652501818038481887292586761908539060621062476624183797642192144089085471623427631147145829444622907616965789246189452579461486179419683809721264249454095390888738766792656099031478631636374334738768659274335718498351699727605493417098507377475516412886334228506990118836446923744266609628825702592961724441499732828761906141489209612010502071430,
  3450560366424379405984804698843439154783559061685689]

private def localReplay434_model : ClippedChartReplay 64 34 10 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay434_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10713584504463/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(1023010360911/2500000000000:ℚ),(763178513483/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay434_tree : ClippedChartTree 34 10 1 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233262895972988989456012058219859839206370982932633859000371934109891921146917601058811865491772146560856252863092910810265568416838466291359502552438474369158420664064004229305828363594822871109883132318263747767475217472815880669987366690332800 (-1861983075942090015939/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3148705935184296196685588934175659815112415211941921968919042433881883012394631955674185042713453198453317267642349589852113256022483435253146274686338955686461250309074428266249586534385303077499465009459139983702009490651195302957675724530835584 (-906644055338152419/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3043725445267114388251169945057213623141576856459126907686894680133203967504951418641446889394459369895564440684623076831169004551211606327179755025207750956611149224142134539055314939861302443807199512466257495576076619004758620586540626451800192 (-438207884606953503/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2951718150461590621508097621588808424368066943379870996841397007292659796466983697714331895361092705351877197311118025258861965329124958749373156299472698679780235922441773565894664972614627038837873231560496080285302568027442389308993358049476736 (-42496151477030004429/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225005159177288932275981680138773980972666690499586429368396483567636429548812676311986412364491285076396160000153444774886072588158119684875084335636736838258703219603206582215012475666839888191057897693979867086423543203864807540445328691097730 (-928613774820368427/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3063075580353498479591858083561129120483614429044671103082191530475149033439663414120123417266627021075338850949362487669658249829837007441442472579227358712339640553083645213373724345073052659096327554879032455980969520565677446622538191487492224 (-881987492709953571/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3209069255855990469691833182150747460193282790334720786967408996516932772615303056394767182298270574435812257282792166136431401595307313078307750869880858969546210203288076501532651471129006409247213306270048760958625965553196695882758491233169538 (-184805032619607117/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3205993842574275647443310594694717055162865435091149054889300823765519554750911230029062307472593609664123130894631665297470044769948100342096681328752147845612205587429344039558602263153855271386079564527956087225608617391893022639809308200562818 (-14424056499497133/3906250000000000:ℚ) true))

private theorem localReplay434_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay434_model.capPower j) (localReplay434_model.caps j) (77/25:ℚ) := by
  decide +kernel

private def localReplay434_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤34) (j : Fin n) :
    Fin 34 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay434_supportThrough32 : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_supportThrough34 : ∀ j : Fin 2,((localReplay434_model.core.support (localReplay434_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 2,((localReplay434_model.core.support (localReplay434_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_support_checked : ∀ j,((localReplay434_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay434_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay434_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h34 : j.val<34
  · let offset : Fin 2 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay434_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay434_supportThrough34 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay434_tree_checked : localReplay434_tree.check localReplay434_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay434_model.core.parameters p X localReplay434_model.core.orders localReplay434_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay434_model.core.signs i (localReplay434_model.core.orders i 0))
    (bank : ∀ j,(localReplay434_model.bank j).eval (chartPoint p X)≤(localReplay434_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay434_model.core.orders localReplay434_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay434_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay434_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay434_model,asRow,Row.eval]
    simp
  exact localReplay434_tree.sound ⟨hCore,localReplay434_cap_checked,bank⟩ ranges localReplay434_tree_checked

theorem exclude300Mixed383Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay434_model.core.orders,localReplay434_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay434_model.core.parameters.k:ℝ) (localReplay434_model.core.parameters.A:ℝ)
      (localReplay434_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay434_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay434_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay434_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)+(localReplay434_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay434_model.core.signs i (localReplay434_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase397
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay435_anchorFacts :
    (5621/5000 : ℝ)<cyclicRatio (309/100 : ℝ) (21267/25000 : ℝ) ∧
    scalarEnvelope (309/100 : ℝ) (100831/125000 : ℝ)<cyclicRatio (309/100 : ℝ) (21267/25000 : ℝ) ∧
    (175199/250000 : ℝ)*(3:ℝ)^(1/(309/100 : ℝ))≤1 := by
  let v0 : ℝ := (309/100 : ℝ)
  have h0 : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (309/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21267/25000 : ℝ)
  have h8 : (⟨(21267/25000:ℚ), (21267/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21267/25000:ℚ)
  let v10 : ℝ := (3733/25000 : ℝ)
  have h10 : (⟨(3733/25000:ℚ), (3733/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3733/25000:ℚ)
  let v12 : ℝ := (28733/25000 : ℝ)
  have h12 : (⟨(28733/25000:ℚ), (28733/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28733/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (100831/125000 : ℝ)
  have h16 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100831/125000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(24268202969/40000000000:ℚ), (6067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21267/25000:ℚ) (6067050742250,6067050742253)) (right:=powerIntervalFromScaled (21267/25000:ℚ) (6067050742250,6067050742253)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(28055923071/10000000000000:ℚ), (14027961537/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3733/25000:ℚ) (28055923071,28055923074)) (right:=powerIntervalFromScaled (3733/25000:ℚ) (28055923071,28055923074)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2574090157053/5000000000000:ℚ), (5148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (5148180314106,5148180314109)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (5148180314106,5148180314109)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(104268202969/40000000000:ℚ), (26067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(28055923071/5000000000000:ℚ), (14027961537/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(85205726442409/10000000000000:ℚ), (42602863221209/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7574090157053/5000000000000:ℚ), (15148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7574090157053/10000000000000:ℚ), (1514818031411/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(3408769070443/2500000000000:ℚ), (545403051271/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (104268202969/40000000000:ℚ) (13635076281772,13635076281775)) (right:=powerIntervalFromScaled (26067050742253/10000000000000:ℚ) (13635076281772,13635076281775)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20004264288957/10000000000000:ℚ), (20004264288961/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85205726442409/10000000000000:ℚ) (20004264288957,20004264288960)) (right:=powerIntervalFromScaled (42602863221209/5000000000000:ℚ) (20004264288958,20004264288961)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4570022903549/5000000000000:ℚ), (4570022903551/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7574090157053/10000000000000:ℚ) (9140045807098,9140045807101)) (right:=powerIntervalFromScaled (1514818031411/2000000000000:ℚ) (9140045807099,9140045807102)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14671178859259/10000000000000:ℚ), (7335589429633/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(2050024966691/1250000000000:ℚ), (16400199733533/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5466733244509/10000000000000:ℚ), (5466733244511/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(4009316216159/10000000000000:ℚ), (2004658108081/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2664410570367/5000000000000:ℚ), (5328821140741/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(429977096449/5000000000000:ℚ), (429977096451/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(2995341891919/5000000000000:ℚ), (5990683783841/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(702627704329/625000000000:ℚ), (2248408653857/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(24169/125000:ℚ), (24169/125000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(429977096449/2500000000000:ℚ), (429977096451/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11241994143171/10000000000000:ℚ), (1405249267903/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (702627704329/625000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(1405249267903/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14269480852619/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21267/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num] using ((by norm_num : (5621/5000 : ℝ)<(702627704329/625000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (1405249267903/1250000000000 : ℝ)<(702627704329/625000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(175199/250000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay435_rateCell0 (p : ℝ) (ha : (309/100 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21267/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21267/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21267/25000 : ℝ) := by
  have hpI : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21267/25000 : ℝ)
  have h6 : (⟨(21267/25000:ℚ), (21267/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21267/25000:ℚ)
  let v8 : ℝ := (3733/25000 : ℝ)
  have h8 : (⟨(3733/25000:ℚ), (3733/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3733/25000:ℚ)
  let v10 : ℝ := (28733/25000 : ℝ)
  have h10 : (⟨(28733/25000:ℚ), (28733/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28733/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(10/31:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (100831/125000 : ℝ)
  have h14 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100831/125000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/309 : ℝ)
  have h18 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/309:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (10/9579:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(378577942667/625000000000:ℚ), (6067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21267/25000:ℚ) (6057247082672,6067050742253)) (right:=powerIntervalFromScaled (21267/25000:ℚ) (6057247082672,6067050742253)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(27527434749/10000000000000:ℚ), (14027961537/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3733/25000:ℚ) (27527434749,28055923074)) (right:=powerIntervalFromScaled (3733/25000:ℚ) (27527434749,28055923074)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(85149614596267/10000000000000:ℚ), (17148375400581/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85741877002905)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85741877002905)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(642141300417/1250000000000:ℚ), (5148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (5137130403336,5148180314109)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (5137130403336,5148180314109)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(1628577942667/625000000000:ℚ), (26067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(27527434749/5000000000000:ℚ), (14027961537/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(17040933893153/2000000000000:ℚ), (85797988849053/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(1892141300417/1250000000000:ℚ), (15148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1892141300417/2500000000000:ℚ), (1514818031411/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13619792588799/10000000000000:ℚ), (545403051271/400000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1628577942667/625000000000:ℚ) (13619792588799,13633416501252)) (right:=powerIntervalFromScaled (26067050742253/10000000000000:ℚ) (13621445361593,13635076281775)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(2494936494059/1250000000000:ℚ), (2004915860217/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17040933893153/2000000000000:ℚ) (19959491952472,20004183980271)) (right:=powerIntervalFromScaled (85797988849053/10000000000000:ℚ) (20004221177663,20049158602170)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1142235948603/1250000000000:ℚ), (4571348692821/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1892141300417/2500000000000:ℚ) (9137887588824,9140545504450)) (right:=powerIntervalFromScaled (1514818031411/2000000000000:ℚ) (9140045807099,9142697385642)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7319171356287/5000000000000:ℚ), (7360302468431/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14253124614263/10000000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14253124614263,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14253124614263,14269480852619)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(511918786927/312500000000:ℚ), (16400199733533/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2730233530277/5000000000000:ℚ), (5466733244511/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(31286879537/78125000000:ℚ), (802763068361/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2639697531569/5000000000000:ℚ), (2680828643713/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(428651307179/5000000000000:ℚ), (107764051397/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1617192493273/10000000000000:ℚ), (-202149061659/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21267, 12500, -1⟩ ⟨21267, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-245289722917/2500000000000:ℚ), (-979573451199/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-3041592564171/10000000000000:ℚ), (-756720491051/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-569957607/4882812500:ℚ), (-232238161051/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9577108354661/10000000000000:ℚ), (9580870001381/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨1628577942667, 1250000000000, 1⟩ ⟨26067050742253, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10748143180517/10000000000000:ℚ), (-2684574789979/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-9508318124679/5000000000000:ℚ), (-19016636249357/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3733, 3125, -3⟩ ⟨3733, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-26676464187/5000000000000:ℚ), (-52347921349/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-26676464187/2500000000000:ℚ), (-52347921349/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(14755303820791/2500000000000:ℚ), (29715870150243/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(3682156839151/625000000000:ℚ), (14831761114447/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(1456366673021/80000000000:ℚ), (183913837819143/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(5304490133443/2500000000000:ℚ), (4316989643227/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(5356177863189/2500000000000:ℚ), (171952837859/80000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨17040933893153, 16000000000000, 3⟩ ⟨85797988849053, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-276144198603/10000000000000:ℚ), (160236763379/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(59494926541/2500000000000:ℚ), (123911863383/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(95304222707/10000000000000:ℚ), (12433983457/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(10062972857/2000000000000:ℚ), (13333351603/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1197236931639/2000000000000:ℚ), (46838120463/78125000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8762782256741/10000000000000:ℚ), (8825413981709/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10462154961313/10000000000000:ℚ), (1363547492987/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4583879293113/5000000000000:ℚ), (4813548443733/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9218073450511/10000000000000:ℚ), (4840215146939/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(696800305817/2500000000000:ℚ), (2874736886781/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(16032899380981/5000000000000:ℚ), (34731723755947/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-268584861579/1250000000000:ℚ), (-2148678892631/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨100831, 62500, -1⟩ ⟨100831, 62500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1106178637639/10000000000000:ℚ), (-551902183317/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3429153776681/10000000000000:ℚ), (-3410755492899/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(209/100:ℚ), (21/10:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6368490845247/10000000000000:ℚ), (6382189398733/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (6368490845247,6382189398733)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (6368490845247,6382189398733)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3429153776681/10000000000000:ℚ), (-3410755492899/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1892141300417/1250000000000:ℚ), (1514818031411/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-1132696120503/5000000000000:ℚ), (-45031883991/200000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-891461059/3200000000:ℚ), (-694629650231/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1892141300417, 1250000000000, -1⟩ ⟨1514818031411, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(256563179959/5000000000000:ℚ), (21368864393/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(24169/125000:ℚ), (24169/125000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(883414420537/5000000000000:ℚ), (1767758824909/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(90660645181/10000000000000:ℚ), (94437496523/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(90660645181/10000000000000:ℚ), (94437496523/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(36748388629/5000000000000:ℚ), (74323780951/10000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(36748388629/2500000000000:ℚ), (74323780951/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1219806689339/2000000000000:ℚ), (6424601189757/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (100831/125000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7360302468431/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4571348692821/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (16032899380981/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(6424601189757/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(100831/125000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7360302468431/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4571348692821/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(16032899380981/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (6424601189757/10000000000000 : ℝ)≤(16032899380981/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary309d100To31d10 (p : ℝ) (ha : (309/100 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    1<affineFrameK (309/100 : ℝ) (5621/5000 : ℝ) (0 : ℝ) p ∧ affineFrameK (309/100 : ℝ) (5621/5000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (175199/250000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (309/100 : ℝ) (31/10 : ℝ),
      0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21267/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21267/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21267/25000 : ℝ) := by
    intro x hx
    exact localReplay435_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay435_anchorFacts.1 localReplay435_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(309/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(175199/250000 : ℝ))).trans localReplay435_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP31D10N64 : supportGrid310SharedP31D10N64.Valid (31/21:ℚ) (31/21:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay437_supportWords : Array ℕ := #[879342230763079611663718608005323102064768848169261427044260280091725438780055174458093945050460656807210781748607996104389845778927373896913809857503433279284338992627498294007317634813548673021198305409487731777254782327531755254992931664864698759071846308970044049866310358730910413240416624955017697670331412719437077568077423142522639708408916205629852433115748869860958104996347139072068072223685080076462002,
  740675227330018122585404931888818811740827288662240869666147000630913031877289030398560115954773330762785919145628900117406848832657976502287460601055469001173964727645331372390445219022147142211728469237336945889797023191553550846772173254435108780159373836807283952721360402724480657419021427917527174587276395171860466367479317987371250948357574667375611662457125652994837249985505841241946303790400868201529993,
  22341798209769784385286192554605294944423093130754910737409905196364338766829316386921683543856663601015729139772385171809060855489793562186087224949632628]

private def localReplay437_model : ClippedChartReplay 64 38 8 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay437_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(535330647669/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay437_tree : ClippedChartTree 38 8 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251026251999798582444529023961943838375128073709987759868204528898203261832815343589699326075822222205474930965593871274378749978246805316003695355371698856207908462713901608638417875607072562517654831461995548009680135696772412601891188478583040 (-468053185005971902869/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3140746930644576703807693878071061690058494185327185788077271973881817840156702885553921705241956017632966116020379101795351615885665353152955375208538656592352009097743722980751595568689466744669854682480714510423019379685917067756480044510736512 (-180870461250726417/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2906243359953536482381946255234153152875700559966101388888290701064292210044318093956362611973165498853178934701634570744572902635621534557886977892714311093819172194905032459571452025266859134224252013161310442894365235161202251419993706074054915 (-167365787180252032881/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3112358510369874220859258437233171473371060543157618857020079660956221149820716299085404389754128334381859131089333837921656648987161483409420419724481074294229675545283313930762436003496439955888393839965184705319985765303335176939375100419055746 (-89617811010608991/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240027492427420129111541496750751849250139537939136700626518516846024400491424665391378021507533056643450074994341111164237392601389328325689017525868675502635702073375297182135706992461182243381975065689803552534854092128686829633040910313058561 (-74635147833336545559/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3142979699649266799421682364096587404672321103273070896545530429408470136566628969531019575506431682367798208019432404261882006428844145865993433514778318603251282045285714976647349302146410421565026287342593493544033862837875782575432875785584768 (-45249761797781043/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3227830131213800389513806867108112219991758227152912212842942666683513758714620800557065397988037653263362110183652717425910584163348186421883117120037379531936630074981301665759487994255878001216521367702895432126887515328929065245697528345702657 (-185885439891357669621/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3190828042826112021309391229470860554942616963058828344295156019010679358871163466481202720969170245754290263830073170412384374057516421576359624873810811007024181226852262985200812156771308339270878780794295838884060310777174547066452015892267271 (-229693193932201788309/62500000000000000000:ℚ) true))

private theorem localReplay437_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay437_model.capPower j) (localReplay437_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def localReplay437_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay437_supportThrough32 : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_supportThrough38 : ∀ j : Fin 6,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 6,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_support_checked : ∀ j,((localReplay437_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay437_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay437_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay437_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay437_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay437_tree_checked : localReplay437_tree.check localReplay437_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay437_model.core.parameters p X localReplay437_model.core.orders localReplay437_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay437_model.core.signs i (localReplay437_model.core.orders i 0))
    (bank : ∀ j,(localReplay437_model.bank j).eval (chartPoint p X)≤(localReplay437_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay437_model.core.orders localReplay437_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay437_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay437_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay437_model,asRow,Row.eval]
    simp
  exact localReplay437_tree.sound ⟨hCore,localReplay437_cap_checked,bank⟩ ranges localReplay437_tree_checked

theorem exclude300Mixed379Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay437_model.core.orders,localReplay437_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay437_model.core.parameters.k:ℝ) (localReplay437_model.core.parameters.A:ℝ)
      (localReplay437_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay437_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay437_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay437_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)+(localReplay437_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay437_model.core.signs i (localReplay437_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay437_supportWords : Array ℕ := #[336235907143812327091806256710629153333810678043714879985269367396422820568015284498445607948140529144947224121573102845500063759018743224604177850556518970886374801305400895811976267435635886780444183248830937988974297865340142835362225037784270382705901345663135550813914765385587434468078547860137922669850525823274866252070883528736529148284537761452456302112514676360541173578524730773486327815114708470864727,
  539419040969531446126575040813409131737417719685915430824260327047963138483604306273164306716501478042023046488230005728454872108314334474812617650256581269965336703097764512728519790273079222646308166505367021616309853086480675918851208449606129804030543138098897152848451967047427832331668321707612012474638971136165795113499697205108991142727740889885582786216958961080262419995307796225275277089965847717087306,
  25386143568029928113245169]

private def localReplay437_model : ClippedChartReplay 64 33 6 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay437_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(535330647669/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay437_tree : ClippedChartTree 33 6 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250747992631882434256636924758637155563504884787042875932919482773567645544431209149138274734283007655709954887326864061762327109726860791435244453222198608655153429554771664050870506979358823842207882141091419976276618836656064200053562209345664 (-374410487517309367641/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3164177916610813411904023294232998372828500772349469951687154483961501334546663535206111414949059750958814571236067559190174419581636911450402163594913834076457718652324067876038458468553430393427862887632290850682322094257271715706160764936929408 (-36443962622498991/10000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3059333443769289625514708951703385849889922277116893343756396956092120440370079840820571102731234414932353735801707048743243056742258966951001682992267445467102635770063244669129561824014898190087406260976890871434969290848578970346143146785415296 (-88090996900751817/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2969265785802723865779323118240387673819881989360316167754645982755587473055096969388292323985494069058975161035070356838270130030843366625975547734969886691301313971861167102122311695302489679416661152195965378345069415452250429692429211513548928 (-341990291469610370649/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3239330059792831469944325864186233789500061366585390581735362940497926699660221047953706593682879851032244701902210274610392629590100242792785983399057305222464584641076198374947125925091645996695449055536537545697925917569291737549805695011672194 (-186547702020859287/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3135709454115986204821822054377669350839340738188612925987025146296012566197938087173101389310654814941434232785677104404531326930849007963958828816984201149603302009666581732377219891645418077884944338579375442463623949776597565821640578718068866 (-180580362176580711/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3078473510354106617407463935724161879638152275233687441130690364512631991791846959390346689583158940691898285714051085495280927720959258126618844823360596952054294945531665008317057179691651613980466242989464237785903625833566219562420177137406080 (-177284236077859407/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236567235734589114394530537727887378201127072962742554351824278373788041806606299419762335857157023899887130352849595857115562698309157885541575545511259368323768854846162161301845910589793709082627988679539081566573822192544694515519032768999554 (-3727771984431453/1000000000000000:ℚ) true))

private theorem localReplay437_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay437_model.capPower j) (localReplay437_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def localReplay437_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤33) (j : Fin n) :
    Fin 33 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay437_supportThrough32 : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_supportThrough33 : ∀ j : Fin 1,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 1,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_support_checked : ∀ j,((localReplay437_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay437_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay437_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h33 : j.val<33
  · let offset : Fin 1 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay437_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay437_supportThrough33 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay437_tree_checked : localReplay437_tree.check localReplay437_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay437_model.core.parameters p X localReplay437_model.core.orders localReplay437_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay437_model.core.signs i (localReplay437_model.core.orders i 0))
    (bank : ∀ j,(localReplay437_model.bank j).eval (chartPoint p X)≤(localReplay437_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay437_model.core.orders localReplay437_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay437_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay437_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay437_model,asRow,Row.eval]
    simp
  exact localReplay437_tree.sound ⟨hCore,localReplay437_cap_checked,bank⟩ ranges localReplay437_tree_checked

theorem exclude300Mixed383Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay437_model.core.orders,localReplay437_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay437_model.core.parameters.k:ℝ) (localReplay437_model.core.parameters.A:ℝ)
      (localReplay437_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay437_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay437_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay437_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)+(localReplay437_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay437_model.core.signs i (localReplay437_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase397
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay438_supportWords : Array ℕ := #[299369932619511779508649480858670351383594873623074805305687430836797144828564522611808023882143710615315279809960944736322294437697251205329238214280267964618087427263610211540108531285335678721843225796417963642512826928639638452165159773501723395181828716702973801963978998117696285063061194306066356299826389188392670519594283515615699316372782936282129188989657564077813912357816136389313878789071970136939362,
  506414303964518801873448255117781027221986479979766675106340192170411298098403389649289112508193976238184160109675692442775010711542335386911234491041227570086795027741399717123346342150720957988904666905607888575076031711127840789628870313914596136687723698200742126381310776107192714617454083002034675633251254011551822524048052880445092977158388970929050193693242484919545890467694103412362690232458606127988000,
  855943945033524029839178229162616662610032618848868099845437715934508092308879437039986278196517246788154491564634668941330693282]

private def localReplay438_model : ClippedChartReplay 64 37 9 1 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay438_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay438_tree : ClippedChartTree 37 9 1 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3179121275565005049092379376459385528050826208490321535020131470051271280896295773499652433572463469706891271245655911140698894561024677861609677266317221022877338069014897957158927861345285217936688948365207370874087518323145346725224341178880130 (-286063095146056941/78125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3099798419589878120014844186216138333474505830747176147661148120896588553495594192360221981288867966418868167564727715406158105611624749931814617223349644342578450658678702433097894372409475066519392565372924813858021457998378787225880362527580288 (-446280766916170239/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2903908513024773479498189966230307479779065503619953427452251761706683512330594884297439607527959628443595170139802002723472664977575827442421984064719487557424126830685978353558086564823775279232767544809615793035065985698126685920012793291645056 (-83615664415006474053/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2997134700031082582513664769053320398860995283036357367157342073084760051973221557363233242210589347989272423787842553266167962277423080129648548069564333210921585594504635033363425590289440980879323884349464292100047548085453724619657672233746560 (-215750087631336339/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3173895792285725861131460437543011810501306634075971112889800838129738595690673493329495644595322265557419498438824963847502610157044880499275862210934886290803486969255596897231893773681193768953950060318569529567991872596061085499822627788652674 (-913897272958690629/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3017057502950753008446492791199333243905706325423156317149551623061101459837724889245921082043754911967758195804678064969592656404034630500345438493428147705232627408279908853799433872526894570513460517524012980966227420058320783369824830040768640 (-217184244990744267/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3163911743019056934677883196945268352846984972700002294840057500639778723392862105966479343770852122480192900730912932860277548503340250274773212367400786286742474674280637593973665532614008463964124057120729255670405953840791125940445680268587138 (-28469451520815921/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3163238299608267627772660348164843979483882056614958490520530359052019507913693676318036334233548014501249336596688313750925400711473904528383855214970603112682456703144370669800438381645744978191782534867918539327265565851812949650969425046220930 (-455414260804273239/125000000000000000:ℚ) true))

private theorem localReplay438_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay438_model.capPower j) (localReplay438_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay438_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay438_supportThrough32 : ∀ j : Fin 32,((localReplay438_model.core.support (localReplay438_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay438_model.core.support (localReplay438_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay438_supportThrough37 : ∀ j : Fin 5,((localReplay438_model.core.support (localReplay438_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay438_model.core.support (localReplay438_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay438_support_checked : ∀ j,((localReplay438_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay438_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay438_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay438_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay438_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay438_tree_checked : localReplay438_tree.check localReplay438_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay438_model.core.parameters p X localReplay438_model.core.orders localReplay438_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay438_model.core.signs i (localReplay438_model.core.orders i 0))
    (bank : ∀ j,(localReplay438_model.bank j).eval (chartPoint p X)≤(localReplay438_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay438_model.core.orders localReplay438_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay438_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay438_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay438_model,asRow,Row.eval]
    simp
  exact localReplay438_tree.sound ⟨hCore,localReplay438_cap_checked,bank⟩ ranges localReplay438_tree_checked

theorem exclude300Mixed383Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay438_model.core.orders,localReplay438_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay438_model.core.parameters.k:ℝ) (localReplay438_model.core.parameters.A:ℝ)
      (localReplay438_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay438_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay438_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay438_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)+(localReplay438_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(61/20 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay438_model.core.signs i (localReplay438_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase397

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase399

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase399
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay439_supportWords : Array ℕ := #[317241272849193633761032190006935255088508495846880313683185598746590842701972477792948574501014219084038053169896905019525788052304340138689383852795004390864431477618856627069430963045577660992519152475446708876604298872697433171245003107323937729911578816665764812539894079965064303122309436914479460851972643725337179081291841861626851973477202413100021388059584845228827550337419586548778600674291540807313168,
  401937239051199419936471975877990771992038429297607275850494917190551351188440765336750111388999652982179192833287812107284897506793088061592301848913345243675107146522689290349440970142244043393806717344547720870271531530929025390679568979633681174140371129773308623945588560210728740081677696611419096517239031473804188022233515506152278615969377166112039460215887047380330887718828692330656581061476901612811718,
  70766328016788685225090221327371905451965462231746347061894424783449088826733850344725575172174173773647871015182513058362009529890077320786837864077718781]

private def localReplay439_model : ClippedChartReplay 64 38 11 1 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP307D100N64 (by decide) (307/207:ℚ) localReplay439_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2145551285221/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(327292992139/2500000000000:ℚ),(153692650769/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay439_tree : ClippedChartTree 38 11 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3197447844389010473617296323759742367357591989343218802240569060024098481032927573113669488414452962071534657247124537881095891298393753139734755319484451018149255311014528961842205106558443996827327243416717086289843534278881088952184415235379330 (-184135781788259698713/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3116326187332888461752252053294585280117266002391011258032252014077156151039042764201572029499850336183923205838888353570263957951091555229179436631128440843535496076311698670515222575222385956199866142429524095499948599212978722419031930490052736 (-897320556213369351/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2920404138854463243234561304389157447401426843867313688648648249536604117366466227289739774899834932018288784092059816489601399466081956223909487390385602882631808308181634347384898784165748951795613598364670841536704995253479459828543049931997312 (-420453209853569697747/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3012624054760829037872964946210248929202044005345821302367141132407957417750738953855515659078484500425523223843591381820940675334438316466545036275168238755573429105123201133235132186939896138694940008427042055013300138186295595032088720611438720 (-1734920759228180277/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3188272161637671487222982419551835297901457077925690431259250142208700899482144659476780492464797910163509582546220179861332223873717618884603500433021057161461434628417559899409819815054761295775110932414746731664970815351710035844917246019178626 (-229509201986767101/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3176316906651214239591343152856336703006831416977141797242905347821548629385670129530341062940668670309215469717459599834982722392181803768032732842481320030922115165719183283434718299074092587646501692453044618679350347046309590434874988241186946 (-1829188782012940113/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3094571347447784860531357544524763140473158171251552049926350813554855851470254381395095786436955360846409938635314208199369120893230798718327386724263292804142540195522366534374114862429368452964155655439383925404177718048069495425062302963781762 (-111382054957771359/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3032361195153633958108188441801127199038937308960471068841294914497618724041502789091134155562777462551205069820854185240618311448319101948344695727655540028559261306305181129543876265414953289919743609102494459172359559028298778690642624234815616 (-349257411542632893/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3186616592632326692376555283542730294141482887101363836233260962166913472264584894301606542865694282945946817599528724636659498150429120933802572893431705389886883483933185940714895099444572167561229631001964289558152070795336854321928817064362114 (-1835120201439025377/500000000000000000:ℚ) true))

private theorem localReplay439_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay439_model.capPower j) (localReplay439_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay439_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay439_supportThrough32 : ∀ j : Fin 32,((localReplay439_model.core.support (localReplay439_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay439_model.core.support (localReplay439_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay439_supportThrough38 : ∀ j : Fin 6,((localReplay439_model.core.support (localReplay439_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 6,((localReplay439_model.core.support (localReplay439_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay439_support_checked : ∀ j,((localReplay439_model.core.support j).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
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
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay439_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay439_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay439_tree_checked : localReplay439_tree.check localReplay439_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay439_model.core.parameters p X localReplay439_model.core.orders localReplay439_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay439_model.core.signs i (localReplay439_model.core.orders i 0))
    (bank : ∀ j,(localReplay439_model.bank j).eval (chartPoint p X)≤(localReplay439_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay439_model.core.orders localReplay439_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay439_model.core p (153/50:ℚ) (307/100:ℚ) (307/207:ℚ) supportGrid310SharedP307D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP307D100N64,localReplay439_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay439_model,asRow,Row.eval]
    simp
  exact localReplay439_tree.sound ⟨hCore,localReplay439_cap_checked,bank⟩ ranges localReplay439_tree_checked

theorem exclude300Mixed383Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay439_model.core.orders,localReplay439_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay439_model.core.parameters.k:ℝ) (localReplay439_model.core.parameters.A:ℝ)
      (localReplay439_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay439_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay439_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay439_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)+(localReplay439_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(153/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(307/100 : ℝ))≤(((10487656032001/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(307/100 : ℝ)=(72100/1663633 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10487656032001/10000000000000:ℚ)) (p:=(72100/1663633:ℚ)) ⟨3, 2, 1⟩ ⟨10487656032001, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay439_model.core.signs i (localReplay439_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(307/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase397

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase399

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase399
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (61/20:ℝ) ≤ p) (hb : p ≤ (31/10:ℝ)) (j : Fin 2)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![379,383] : Fin 2 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (153/50 : ℝ) with hi0 | lo0
    · exact ProjectionCase379.exclude300Mixed379Ordinary61d20To153d50Projection ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (307/100 : ℝ) with hi1 | lo1
    · exact ProjectionCase379.exclude300Mixed379Ordinary153d50To307d100Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact ProjectionCase379.exclude300Mixed379Ordinary307d100To77d25Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (309/100 : ℝ) with hi3 | lo3
    · exact ProjectionCase379.exclude300Mixed379Ordinary77d25To309d100Projection lo2.le hi3 ordinary P state.negative chart
    exact ProjectionCase379.exclude300Mixed379Ordinary309d100To31d10Projection lo3.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (153/50 : ℝ) with hi0 | lo0
    · exact ProjectionCase383.exclude300Mixed383Ordinary61d20To153d50Projection ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (307/100 : ℝ) with hi1 | lo1
    · exact ProjectionCase383.exclude300Mixed383Ordinary153d50To307d100Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact ProjectionCase383.exclude300Mixed383Ordinary307d100To77d25Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (309/100 : ℝ) with hi3 | lo3
    · exact ProjectionCase383.exclude300Mixed383Ordinary77d25To309d100Projection lo2.le hi3 ordinary P state.negative chart
    exact ProjectionCase383.exclude300Mixed383Ordinary309d100To31d10Projection lo3.le hb ordinary P state.negative chart

#print axioms solution
