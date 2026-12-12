-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_329_332_333_337_76d25_153d50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-12T01:47:47.699752+00:00
-- url     : https://prove2.me/submissions/c88e98d9-65de-4322-9641-5e0c9bb765c3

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
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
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
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(76/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))).trans localReplay88_anchorFacts.2.2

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

theorem supportGridValid310SharedP61D20N64 : supportGrid310SharedP61D20N64.Valid (61/41:ℚ) (61/41:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase329

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[228277459199332221220729895867443824275756200582731512866291571691617458078936024294323442213123299102670473064110136629439928160293598040029970603204111427288184847225770009609002217891397336401950259152874271496676133147277135214733905005506450884829711411151344783814262335163647965709939574062125546059246413633101113579546508147384341712451447257053631920170257435372803918638016081642931895013829955256338237,
  212035634234186631762617687483462124230549102447842467106989952107269885704820078180077301182361375330976778786624612794941044967511252963833956207577533949430512497229639408976853848533398598363245070390782587395452651407809038626308894744787495831057603543548129988793107856719866598297410999907653342652283415342009608048313659035763250723308763544192082973795423828167010258021196649776160434077750319919398203,
  743523121178452340131388298590657339038500295710127276985703036660339233105347780239026746063128926730768370722252750275333328870380986759296109550407133074122670296690523893702739699934620962814268704819325315400253358276321474701713670681720202746197522545454982200184495214837574830791278160137185123042332749469588028358065149858019113713389480407312759203811073097821931438975820387869963285791118278938842405,
  49626201780954226548295335397727937517978867833076239384161475427273928820735927333050055843642425156888974437991849212193574036054492774059906599457946868171706507681755243759874336375906527132668610165086500344204047440719972922534184230396809564973697281113218945003527106083584753077571721427838290937144072870103725646169629232354730025130346815062450174402847409844586060758047963186363341005826400259367745,
  13913416626128501445385845928272478608319053375871900048622047721661307488787174333031363852153392922523614596636722189480258637966236141726267236838115425515096922828739566535112519081726706423051030364662845791538926149166126010409713587475700029597393990570200200409892063101345210812341501963034365978321795084426340792092333572244157545397343779455479283840729852009648532512298935487090305074572737940270794,
  1640761571132152882951048180638494158446308994099265417528830389667110693010469066439493176575157395546]

private def localReplay425_model : ClippedChartReplay 64 84 14 0 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1477104287/312500000000:ℚ),(2950654199/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963430544831/10000000000000:ℚ),(21238936159/625000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8431063714941/10000000000000:ℚ),(32264858173/78125000000:ℚ),(61556312269/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8724031337849/10000000000000:ℚ),(51894262841/156250000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8873332702571/10000000000000:ℚ),(390270541941/1250000000000:ℚ),(153912508377/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(296933048173/400000000000:ℚ),(128440983919/250000000000:ℚ),(61556312269/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7176927133613/10000000000000:ℚ),(336502401717/625000000000:ℚ),(153912508377/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay425_tree : ClippedChartTree 84 14 0 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3161397302498439607938787794170901390097125241944690999340347058617086109320554388028066742616085708916612594505598954143870047596640213144668454140540441332254744550919540964125360728823819926530287552986942325992349844271357438997505538754412674 (-182059688702684589/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3159584436074500894902859404753343373116890356357369591277790618708574327280604445959893059938246678071305264442208848146081546468280047991768864296445510055210346614172096820845880783583187170047036860486129189233878999588533005789624496440246402 (-90977642725376847/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3148307677603520162783571223875359239610617977931501773178801272240168710563032763174964116712478764352411912117764485726504660705100182602370482047391619224779359128807324081064105445444695817237020122543622468238290081987335439017356531142754434 (-22663233949220071479/6250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3146857514699026207180810676282146203520563691977286448894264325472516819925868920012558897703694358107136133631859926619771933673324911572212281395163506720016998757896756176814699898178796339354223346194114938119562622477105187311837304923934850 (-181222360709582259/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3142238325841442719262104859375537090460088089508634140244891757901716996109195360650911284488414468010832640597615324453232634167930982995470624966717058307223247999921223276087188188123198111671825548778598706755838766851754757187340722895016066 (-180956350097611737/50000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3135855212743979558681314305899716449723207926986344639785203914485854243140888432199775788118055070834598315321300728816854915131162161758691728425181294282200597531529581639609927038216905442506535794370707778173375765291620009292019670136508546 (-180588753983208063/50000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3160597583564327458862286640813606092788534591353418496132048392797045246845755994723103538812369963166106195347884297603224630825365863173838688963962149390107553452967049162444723559410527604495183146013057474788232042346849490593220185513443458 (-227517033329479048407/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3141000784037790514050463002336945556862193394151969196052082764453562407504747843573963680399693992855226024038655885870163014334249817334648803853073408319103688682598374803295702731873621684197662397462161268242089270548377549086433369953992967 (-452212703595973380147/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3114055285620659583979399203116617006992133665959168673295011979011572404537513278709082764922243615826400500068482858364835899690319487748095617448900185088527314472929821524966674822228184462292110467816945493787763317392222339117250164548239626 (-179333334244666017/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2884541551620719204235902926146052238986534447686072092200616549213732690704029573483660592137690108030238025932409326114126966149430679708556263854394823205889733506948994271961245313695919652348806365763039432625096059603094132420518447529128204 (-181728969655438437/50000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2987988398218338837186249989082661829402812171162903432580487267268824286850600347283251536076909480298952922738182670742164126041811537960698012414698660999460996685346180003367498102821320968160697910942328615336807514375714173414346945475928194 (-172073348227582335843/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2782523222927619410001685144977889413831302032491211754787281916362254000733415592596515615033937787300701298283086582716093988875456706998518023447142129931946076150200640775632351947267694060910300882102054591198058281164262039246969780348715272 (-35984210306791767/10000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3005898450562671637357543605268811592895602224883534981712967689565368960580694141079318844188475107560992884413205127771889394259241517005835882932097386827801451077553223733281355226183662763957849972167512969822293955117185851595348458589536385 (-173104762762784601/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2754108495252225034419366920520084439670340915346649488014858762658142037398832599254938558524872695446256214720927992417431467584977053407734663127149042066056408029071804582622474830741021520024381463819238788487340495886827898206193661026345090 (-179292764753411840163/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2280177962900995186786176811867418938514680383175465722263749783909366242219398408121827567254542345027986404113520401713519326350508377001507740234360801966374915830994710685738379751424363194779095726043007103911098280312236708786453973788590349 (-1805237086461351172713/500000000000000000000:ℚ) true)))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay425_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤84) (j : Fin n) :
    Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay425_supportThrough32 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough64 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough84 : ∀ j : Fin 20,((localReplay425_model.core.support (localReplay425_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 20,((localReplay425_model.core.support (localReplay425_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_support_checked : ∀ j,((localReplay425_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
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
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay425_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay425_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h84 : j.val<84
  · let offset : Fin 20 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay425_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay425_supportThrough84 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed329Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay425_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay425_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay425_model,asRow,Row.eval]
    simp
  exact localReplay425_tree.sound ⟨hCore,localReplay425_cap_checked,bank⟩ ranges localReplay425_tree_checked

theorem exclude300Mixed329Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (329:Fin 409)).1 (representativePattern (329:Fin 409)).2) : False := by
  rw [show representativePattern (329:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed329Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal.ProjectionCase329

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase346

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase346

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase349

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase349
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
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
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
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
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(61/20 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))).trans localReplay426_anchorFacts.2.2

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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase329

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[232551788831963391164728412139636861443350469020179299256549695428054211451681229712548281161266782279148078154347995325766562086265622771359444652584752283870883666450173029580472627378820051099892792920305641972056798104194380029218716178251216591990316476686825500870667182394515175835172112675625699585851649665688063873509792643723334829445508941676916358250052656662403462475928740948882916886895037132192169,
  744410243085430758083165672479356511874653158221196668740402807816111842373053702671684690729979353425315728348738084300024365309050802360730618466842345770067710874538598253817199338106255053486523548352546926366765151376163351340727708479159833104468556002204735865537485552502426838453454552854471925017201701369056963305727063881306812689009952928090206733877309375044684270733371136038876381280506955846107494,
  621292689861673027425222617579231627442172774616003322244715179729732858050954135502803809913007667160862807370482852094069827269683453688245745203319807993417306010259753082480707100125156763791746375296632363610555438290046019179448336531315915234540974883252070840173218011296780186383851131415098179878928582664791734890207121904099984577443456340872119355863198744658854578831962791487714785220819695070585060,
  157740480696125453843467236094052212109860965909372429591350230387630173582893590864665643939969971438677937798832004709913548826909403086304557274147207093024275261422128786630192881171960988302780478233018971948457050748850729486425576404735577567130975862331258726955410119402937467488388984067674687172041919846803060846322850709663896214638512157984746640492238872312303133133920473730080012618357224777613972,
  216709043847776176294071133931863807353439258501366197200655611677302762479216468958224104037884185212689641621521518712670367739430269206233539008510813990613760461053876165621255389253566825559673147829538196178692055291429672569366158022092635368332016022169392465110503953935348180906384792577770815411451044674871451133961825796817261949217774447585271910253556384558240878363745231448588088888334861846770706,
  12561365446711002437578176285562926076538215679354718299707812957464404051749]

private def localReplay428_model : ClippedChartReplay 64 83 12 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5767916499/1250000000000:ℚ),(1440277089/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963969311661/10000000000000:ℚ),(41798604839/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8875237488127/10000000000000:ℚ),(31098594359/100000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2107801821183/2500000000000:ℚ),(2060185790313/5000000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay428_tree : ClippedChartTree 83 12 0 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 0 false
  (.split 1 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3178369326703041209371721510649716988629578097845016757057473690760195202484443874624557712772131325255582890141985990176561829669434119445443701515262443001284310367495119015446806812307532016311434853672582037066304466132558217890868349124010114 (-7149885614295867/1953125000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3177106389141295254413081892951885069487295909877262021603480395815607697125166199443300364873601170638489899413570486993986656259844350222423441029050500173835361977697947742389575934520980135562267825160782819876208247486732641947111436281663618 (-57176356991383383/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3165169992133155248079504413745505193411473115705590416826381472700401504253447869617412333983724676245527715270323337751982879705333865182181876941780590076051393450351865565610590248638455098874238996316141545669829079604876429838393211846557826 (-36455389964952123/10000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3179484265600695345584402045672396816259860976873349062212940925593459425481487634503672356096620370771348247197578433761698983094100654747593467454940329038097217490335965901782836793988506642306550414133554815813801463488195333379733729248333952 (-915506414516432079/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3171717591602273131416628297054484651908847313220661745458802090203755225064575217241794791098564679344899988716875596696421389340755638939674566750387775376668244296171147110246393104552273740744334117260679150925429632158978817036882230897168514 (-456635021029774131009/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3170048374004885531309915071395122042718632375619912369153433935534681694677599195662851420024890619573353248511698870278141176911631962857476744788944559211291117365514711106116837226311525369103248478943972089707348239188948714891300671619973250 (-912789428325556797/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3156027909923294516248130120055625562806778767660531988829335076636955139533645304347033219928939543710548386486018945617968469126504979260967554900248268522407659265567852568503746847049655155303546698074253612252811079714093926443506093219447046 (-908752356816117021/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3129877415945697973074199345588675902283776161222612456734943111635171205259205637747394935309479514017057961877512340323207907764425390941271468109106767357510267338467991844537038611453750857817508624045672519927435291855329104707827441291813127 (-450611257705329912087/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2529187720849970230896002510074314630999293145693449125959810192053427850136299504336896040563707818721394677538703927316882472038858089058779490455547379745195829131540346460702934473496577242072928297617487377611167592933972133260489872273637641 (-913720927930422109371/250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3000136634919379142724664739277235913861804237330854570947365898354243159628518190951326342814087194882219727722053431520566938681776134098889329364126505518060500421793760879619355218671965896935115778264368037095384817973125913848942512124280962 (-863864742952831542597/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2811356446649469756128263197631015959076478824198923333446159421467210155621237537064693661822899648456342662575195478564718138434764611145879108859812844035471684674090776399429962159552423792363750053901332541194597363498963120923089023791595787 (-904376778606072147/250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3019286208634148872161952167399188799433221948783374768689627549020632374074518694446148911909810386889539784198537596107734301156151907862734586942664182845528239833695647818923730435147504672973207051379451623811215608653531283617322335351914625 (-21734467218484312197/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757754518659647269956606314578159969653064289806618828572238036736920059577667830260349927129648350034301512429965632022710713695559045105194019445574674427123111085969593081949107785618220665634690128986541960749760426825160354094246389598347394 (-180173373835748337/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2292906707561666644795889737301817129291298689609939060997755158978577563401305010423180174059362038552725434431191938440834146872846682222164265513455790351722703501030785636502716820715137477151284929757216229328034824338986776284631353386402058 (-1815265792055611448061/500000000000000000000:ℚ) true)))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤83) (j : Fin n) :
    Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough64 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough83 : ∀ j : Fin 19,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 19,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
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
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay428_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay428_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h83 : j.val<83
  · let offset : Fin 19 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay428_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay428_supportThrough83 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed329Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed329Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (329:Fin 409)).1 (representativePattern (329:Fin 409)).2) : False := by
  rw [show representativePattern (329:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed329Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal.ProjectionCase329

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase346

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase346

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase349

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase349
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay429_supportWords : Array ℕ := #[878753425762317174630231961930997373530195968916792272152846030065743227209522487639873074194981749499269472505014653174943110466033093424849415340033717715083146266461502284477513674053010052356712600340089808335056017631562790218828776991279883395014944399175044090129766809558339864196294996778027006541426255429754619044030083713135337591489613105646164006905027289244714019320420464001714028169661929273610360,
  1001663341947776496394032789889654479702932074196653770879720906927984919454585306482647395237573999066814052091099867457660192028686380238744853974599291474610148997634475815669835575795988652452758883190915710794659657762686503678066502373218316987438495089550285514267184332837546553673918183461642110769856209496486689206413198732001934149240070723843303749269453991528430774466225408711182578986847645279221936,
  1068606647019585721750564045277315887002317386679352001020052805012597811464399994331518054460221363535485382275546836653159585320899016991606769736636013114979442318325483915977744377239284122679198219847156291074563004118910917027282787363537542806611301005343568728308916371908639014722144630861067976169851792250460320211456212347453236876016277073658532515414133863178995087226315135908606673331271669150393067,
  550036233385199222709321503146509647771164528638002581801970597327338595957515777115217836902738128130796220239956417221528537064053711839652812846111090190362830857473321467182072385887001540731883679745235636081452091371182108247699474916238896714745065624255772841659905925031551408575203268797421739852104394058279009062574101139208043951845968726310552385092760275343667004676992768667684183787314848459614551,
  996327145402478299063613820573233418393444646846740014513370365301289710976605217610108416512305626885342455205664419022147038277564302801406145870791006343976439212322994584453586626961095529913511520067376365048477679568659845183103584051413601168567174474586885509884824498604443624165745052740731513376424625781311445340201407427848864483310832862649015880053459913304690486728591587086375576840980330219818659,
  1123468116424039413413644259541263929819102149751729627901706663040757859057376757768714058070902596222298492264330130166101536620055914541798454270347569727643215838246323094353127318628475781542490018407600094070520048950157257572384102156708673273743699001160006756969330637052237290070430204411199521845188485943536469584546443795256584758638225911865129417531315307800169467808636625787491632379410237346037573,
  675214286036338674075717720016824562036574565709896631294124112626453094216566982331168430844634412386745161952050124792576339942371153618415781451082820743401607232067622784109052283248578775454242728719581925557241364890202664067235513421413952035288202867366098618563424351945477813943982324329130151968716322430373432915732498325814172283901797885640575836821736550151886132941584910568697508750035904663493959,
  224923878646774649443870286522153298193642770060916371782367421876165618522970]

private def localReplay429_model : ClippedChartReplay 64 115 19 0 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay429_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1477104287/312500000000:ℚ),(2950654199/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963430544831/10000000000000:ℚ),(21238936159/625000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9927317571097/10000000000000:ℚ),(19647711513/312500000000:ℚ),(2950654199/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8724031337849/10000000000000:ℚ),(51894262841/156250000000:ℚ),(99325497443/750000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8724031337849/10000000000000:ℚ),(51894262841/156250000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7176927133613/10000000000000:ℚ),(336502401717/625000000000:ℚ),(153912508377/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6123573834751/10000000000000:ℚ),(128440983919/250000000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay429_tree : ClippedChartTree 115 19 0 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3160770014250053206640406390412423354154439083125038763841652303805714774887863880969857283746972847962004212731477280756713949732528089850165568167837106925379021177132550849795236081623251152214147109497517115873512694791742429488956986831528065 (-18202355800196331/5000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3160451694701677257322058684474681930057268083794960013713750907995753056442975331207754238886872957060962273192323851630248430493220718472150728553705448323172953109873143539725964773771383036299864786159826941032852024027476824799770881839472769 (-182005228508677167/50000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3161280091307236630531884018469454419332942243487599503483915787592054863517377227019367315920134644366093823197075082221987021343908061106188402990206478345271994281183558788386689964756403912576142469438667432062767478833143236216276331272601859 (-28445770858568468211/7812500000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3128039909124673882388063645657345764017278044323569331275097198922157495600862744812936931129721781384162443818573852198656772632541548062164505325162959912955683157512958315308769241725829716447786322561316913043613376872657841492442088720113794 (-180138687640672011/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3092362593713824522346467777043798433981526696977982249849466695057053429336880409090222988955909440568632914816702353571175210583950496400153130278547762720467379110896421320229345889424054127889226113098103763152546231668265122354469588238663940 (-178084088499608211/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3152701534457748414330875646395266961948297856132863894034353835547026681401831057332908128984301425393965122456886728762270722624177978364372852761317270582751262378688575807158607630755954767252121195123196828881622262031904620995112073517924612 (-28368580207978503423/7812500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3158731737681964720635624387032060524425884121267892866015588439044867120192672349645103255659214684214084346086194567960728060498419986288609725860398938395510292622611654652726798361576151903935663512198348810459194229414497737472539361016373511 (-56845680891457825461/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3148636233595927871071856311431729533630322593616941025735101814355942625012614549474807073566490394776105088721259661701758806672840658752651410692732307424495282219466980833745669937853134634077803303241283120026486741963408095928041792421904647 (-28331999614705505313/7812500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3115280481178838472296761243107438177468857825956440470595929037166812364836327480577458873008574999699787946793986923584574858286348121462990156439013092643856119329125922686743477393783118432357976437696435830194865469235992374728762512314458242 (-35880778296284258361/10000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3156706849236604965934100557701590582582272088963541152400653277138315370939775138915686293088980702962703368649425263119812952356168182744047562603398568193188615415554707195815179962929585254448756766702091466979110574083761224199833916579578123 (-9089478259808067/2500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3079638250984556269386970941440617281834126165877525366169241088992305425004359470301884466668877497226588508495095662165462626611712952281932929460312767605947904736393425193252522957561936339252919626829378034959735574546333938646654520815181954 (-5542228582511547/1562500000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3157402614867585845725266276944215187982838951058557394838918670520607751728179670479335892089530106341575078189237912836161717316647428937312606883120161084402210368381254596717082388795270411420733876034117145630386881797532607495727409695359241 (-90914817775252923/25000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3152684525811558635816781442233605386590619979504529662584018587563303248139800269630208225590651615049098682445974159233291529714832557235129166811938910429638267688796133043543186741326219521419693454207799909762784049143059056562243230098169986 (-453894823210726272869/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3080918718131120029587227208777635641972758604342786791759522673263543040222275762493379988409441836593197717741902012910856640390590760889255368834857641328005880207235104684866438916348692193246316180188816506297741466149877684904520672654958722 (-1774250568735333341461/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2951172597483869624693410297938620155892367005665758253729099531697001619788459643586934425592720654737321484339045892707838534363048850609197927693019270754140471076280012156541094535701289363564741767904415066218379002136901800584653135432974607 (-900573095914289562153/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1487494070531779173098030166542475092214751653456893485957761473940143097731228037141139991442718241918844933900177350313192799822889501056130914670782623471639539833366443804171856780826416085158821648625996685863412899901653404632823286727508240 (-22689694294806944547/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2744166277357350188265095943974769684303924410023803514608284482389063656556839609960216706651494193529803261481397864375515997555078267219730721462404352109707912785423906349857002138288995552865028412566283837155827843075131634530104289067790466 (-359562136135695975153/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2157870819808494500425994234952400744413844566738546296675784422964096243727396997680030245596985587091484361706122327760666843686814957586296081321212220803468979819522455366351727298924612100167684873019145796168845716892219564947990762608836737 (-361461919674945197889/100000000000000000000:ℚ) true))))

private theorem localReplay429_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay429_model.capPower j) (localReplay429_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay429_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤115) (j : Fin n) :
    Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay429_supportThrough32 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough64 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough96 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough115 : ∀ j : Fin 19,((localReplay429_model.core.support (localReplay429_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 19,((localReplay429_model.core.support (localReplay429_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_support_checked : ∀ j,((localReplay429_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay429_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay429_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay429_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay429_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay429_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay429_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h115 : j.val<115
  · let offset : Fin 19 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay429_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay429_supportThrough115 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay429_tree_checked : localReplay429_tree.check localReplay429_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed332Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay429_model.core.parameters p X localReplay429_model.core.orders localReplay429_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay429_model.core.signs i (localReplay429_model.core.orders i 0))
    (bank : ∀ j,(localReplay429_model.bank j).eval (chartPoint p X)≤(localReplay429_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay429_model.core.orders localReplay429_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay429_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay429_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay429_model,asRow,Row.eval]
    simp
  exact localReplay429_tree.sound ⟨hCore,localReplay429_cap_checked,bank⟩ ranges localReplay429_tree_checked

theorem exclude300Mixed332Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (332:Fin 409)).1 (representativePattern (332:Fin 409)).2) : False := by
  rw [show representativePattern (332:Fin 409)=(localReplay429_model.core.orders,localReplay429_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay429_model.core.parameters.k:ℝ) (localReplay429_model.core.parameters.A:ℝ)
      (localReplay429_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay429_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay429_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay429_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)+(localReplay429_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay429_model.core.signs i (localReplay429_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed332Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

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

private def localReplay430_supportWords : Array ℕ := #[927641446039756439245913032882846600033647517347776136030870580905963312048413137904219694096355282910719470448062966804649308036317554401426054706308089375373120185580896419212799135925826002713516862938738785385422645846802595138549359552951248622408068176947827200034383981738859684006054467634047857354713499677821507293093590988073396618421075647515389036526683024681041989252421271026563147431717369320452186,
  854209668585538957486737291883032618852429818258270300720269943942731867600943142348743349074537544230370308741765389926553895529203317363853030298472195376943528290566500839281372327260541949828241894432709782256894109194228620633278047872894958158949857445456183180272034443404410127848311835390224852349007674030781655880452315800497226446886813067781475574696726595302094341113597025277468060237112907197343853,
  1048369105583251644692470342279125902321095582078794499291372672453016859749032866309688297690520438974174699017667244941944360944740395787742430503803283495274178493699228036296349152767787001664178705132644516141661864159903960759376609300652288128115007320570419496580332705983162102661527135040627852577990985892821478520287493652510262262989038070804749645382368480912747873872913968353819863114914559198310260,
  1165983558917864162547908161753337577475762060584400819701933521447163058729509739689321899930822195758584272260517123890479420639829816963192785185592432169551979969815343575990184313387870913957722264932547725107765503633933870874129248421993000860612671031553066155812111368034425883199982711298884363978263769841568980281024944551056242982327148848732290792496075274152554222557037228246763172890498489868933890,
  1123250215730530372104664968381869816000249757235056917424669768829683550900024825267761531761939393752896820073577196605638575398949579700102943736700137654174371829918947645795133826383888048390448127199225848026673850540912807023477393381702877754589636734624473936289231918519142069788186330187743791062042918391356266069464556468486974372198057589916623593392373017273499652272284684597556233031371414781457954,
  1091658737886417046803211497070656395922728410732300406016180393197596029728798632717643595697566593689026403573430651552764983760745155726732037462293370310052024008234178684408781106674420663775045894884305228241198082591832015785894868228253790052594447384915653069037321471890837010617647481717572717759512316025177382204229256864601565705605586303817128815880909357057071882631369018553910211457171025906516435,
  577004139335665270555657971493863154607031705593446883208031396178724334583641772080800792886386325338605897287954548260313790172107614947388168404561148371392140138340955429866730135876965712135076589077744701538701864415069103894675982709664930178356702733863819859884652942607407193336408193078924698915770994520522335282211178898645538637066510716741821849204783242141068797240025470502467097382137655989391045,
  43237492208903056196580703]

private def localReplay430_model : ClippedChartReplay 64 113 19 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5767916499/1250000000000:ℚ),(1440277089/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2482095553039/2500000000000:ℚ),(9673213043/156250000000:ℚ),(1440277089/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963969311661/10000000000000:ℚ),(41798604839/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(987367089967/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530808363297/2500000000000:ℚ),(641360465669/1250000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay430_tree : ClippedChartTree 113 19 0 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179320248073805135301713179963315472505393084311026084268003049143696710588327787596626246277816532841619380924315653305084257858530215904770512510228868804398313914894164972629939718769234304880970617610908246615215816746689950807636860744564992 (-457729594637978151/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3178900684103160922165116866798363115033546809050234634722717442125106753940775077500011302825520484418676120474311820184320521942710436329844133780687607468470956746056916922720375084573356160206079339661854770328754842473860419809475833777271043 (-73227070698830009601/20000000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3136753831876535607838771576399487683579593542626519341372276837473514887691196908549238908193202689785629683844641063882516947288917066711319812867535875327569917149624570776604418337802429934925202640415569457817711383734218835257701900057653378 (-225800633365639617/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3101337923469000622124795812301040234003094099495556852459474839816588900454804316213441319095910045858340271602356196153096961721635148531650360567131391506032097799001041761169107570575678469266590837687738513994429401835968938687059148426752130 (-893004802199199549/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3171820008136452506547534056521060924248711050406121711082725561895233726310947536658315837268784856877923094956192376354800036037841991083366836791125042350569681544580620960386449809879718322440248353641759933138214182794798022805922050497642753 (-456649773058309779/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3175874916272653427835030345335728441757558498224026461734953053909030798955588045444254844246362374685422596106763091171554708076273494271938858249262962497631581715726410423207766121409859508623871467515798599008872540583113967318732956048871689 (-365786855300687290083/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3165763966356309015524662502594026323276105512174030527095859225432782879508603480099885802190078246204149595809144680428779620190253375695522845650711731178051597957866820043702135625756781028451613463176820356391218442155780207259879267276484873 (-364622310505796118873/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3112177067445891933469013859664672058323737273719545771151083271195354301220734924608695932702238762863481680265716085245063996072882713048749831322895432912790246446116453050047407656499351067490090349327841852272269413773713349616047234612539522 (-22403146174961889087/6250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3179369398633316266764954920632844670819849106153759987716914974226398505000630902332281551298994599396141173767820788228284997110018770476545848935465779696068388562500186759878741603167564425197075437076332887578713740705534450901008623999504650 (-91547334739760528379/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3072149393556216381265300923444082329248197805721163943329452089770789577646627596085819601693955211148110843702609590350952553686911075731768163220238706197563700644870826014347029805359265416382329811426142741691031782240144582535035336692981890 (-442300109508299757/125000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3177710886324725317427082812586028390143807293583779570417029905075738183153785299202709609991118286254979814283671482662605221889496050744818019735464313141233821406083757951087329385765567017724153325386337617976453248242561484428291451654832392 (-18299915723097339/5000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3164057058849217758078017899021998136502942791253937866861201980586981129925623300199628895895230757177257332565945551759695845324197839131063199939172652816669154043375352311791479627018442157796061711041862550628144176148871815463430213773885709 (-1457702803424901/400000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095945244937203046504521668210846827779954447279460735790630657349764507184057867060195273156436303684825542839620581022473053434453550342836953365096235481341218100622298110105710970615845079726438324532874596737299638917117507679811794919862402 (-111431506685940233241/31250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2951178041292527838602838578423928254977051503687074343748473674117436453560453856775619916399535080605170376389930601177619835551502947857364812996270715363919413655057773366759035181258403619113095343619417357100215635885440802927927873491239183 (-904933914669783212067/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1503796193708258588226006930226392770703832042340385725007948835850734632118045216191428607803601152796847668819855935361533830367412795755049063832432592970468640444287644146234806164526082856113221600034504928307296949800730223984345992844083472 (-912271303347699325731/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2818427980143265389142628343806692531031322753058089572682651110038034486799300062862916712430684390695641937842069688107640705954214921592693082457311873350889411418433981995876653316235139671825829107177756073640934276228487997301229254358245506 (-1808900363766533108613/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2676545604383407515500942251324670128646360792672480730447022213133956159870363572692789489979688420140509208631036229737911200483015942464648571555517399740246929339573370928802679697762420842677614511812638555371557543698423418991419917074288914 (-911888602184522819283/250000000000000000000:ℚ) true))))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤113) (j : Fin n) :
    Fin 113 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough64 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough96 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough113 : ∀ j : Fin 17,((localReplay430_model.core.support (localReplay430_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 17,((localReplay430_model.core.support (localReplay430_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_support_checked : ∀ j,((localReplay430_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay430_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay430_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay430_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay430_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay430_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay430_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h113 : j.val<113
  · let offset : Fin 17 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay430_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay430_supportThrough113 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed332Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay430_model.core.parameters p X localReplay430_model.core.orders localReplay430_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay430_model.core.signs i (localReplay430_model.core.orders i 0))
    (bank : ∀ j,(localReplay430_model.bank j).eval (chartPoint p X)≤(localReplay430_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay430_model.core.orders localReplay430_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay430_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay430_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay430_model,asRow,Row.eval]
    simp
  exact localReplay430_tree.sound ⟨hCore,localReplay430_cap_checked,bank⟩ ranges localReplay430_tree_checked

theorem exclude300Mixed332Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (332:Fin 409)).1 (representativePattern (332:Fin 409)).2) : False := by
  rw [show representativePattern (332:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay430_model.core.parameters.k:ℝ) (localReplay430_model.core.parameters.A:ℝ)
      (localReplay430_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay430_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay430_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay430_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)+(localReplay430_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay430_model.core.signs i (localReplay430_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed332Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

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

private def localReplay431_supportWords : Array ℕ := #[962247523026688094943118592441820921050447705506846214272819880166727065094876578877217011968713831597138034994656324536234727404506736584235448913370838178455605565666851731159310186288302668011677130854186423467688961892098697249538071002700313057777900701637006539487523279784123569747092917233592321118604694974645657295834034824628396746882790099034713080005021547153806841185856727985156341469117580361372185,
  991672922893665472116380062896565175793796789591469707053445307786494700550332199748537059657383462584099150701519228775219618637359768816630089100368209194297300180095522062688536699795962630295741863457243823022769101676075101774515008103899214994398535257458578120050314525194549513731807899580478439682435535666015727231629731123381441401076586265168534488397734554469127504736299987040554973767862777716797311,
  831079608757454889929313734039639891888086567093366852605856129361060039576479519432184696063312005740014300126077536780040122958882963922828204658854840681534095931915152733508420952353992384287200109937788861348730897611674663706035413932268567852405863621865498320220127443958331345955954505292354951385108949691113137340637868673198999132342904652230529443256170415131538217359208340637487255603605332451273060,
  1103213525986642118653255337914128717688544109280506998328933035029346576021846172597221777309928575749930417204007712037299057722103021622341381234162534645434840137959479968075908715073726006891341307627931681502298459216254831058987416757082278982663327353137233845254655192514509719777758132924429243549644462997704417025006140038120536901435311273591618157030121816830016729384047494930370600819117603013986087,
  1082147449720383045894074904632240467635441657688486662582411373311069553015650726864591207619057151012378582493424194963256520443424218395838455796417132776642003637940286816499464875188738119601312363988422556674860803028914472986163224019194771273171858804483348254128026596239110646320705084810679027630155982796163538470971451409816098073842542997168158572759513702754100336684540976618127096375037017842635318,
  1088431943546386771140413781295694603316180948299964193541018078504363109156083084481581991896572796894602274830496952853834807377334983016615698557632538688896061585320696860556974373051784762750737878736999863279166199170246530003771372013495723593139829624475350286164614644677011046408549301280708992782438244483607876381681394393994552037584390102465276753054998248313627632982839123202421751705521290469264333,
  5756372502295639565886920329000858345388073822722619416509156004522263610046843780129286206825030734528032865157619196136522899840127945720447824025848222883524115579155144258653610]

private def localReplay431_model : ClippedChartReplay 64 103 20 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1477104287/312500000000:ℚ),(2950654199/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963430544831/10000000000000:ℚ),(21238936159/625000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9927317571097/10000000000000:ℚ),(19647711513/312500000000:ℚ),(2950654199/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7810297803973/10000000000000:ℚ),(643587486197/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8724031337849/10000000000000:ℚ),(51894262841/156250000000:ℚ),(99325497443/750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7176927133613/10000000000000:ℚ),(336502401717/625000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8724031337849/10000000000000:ℚ),(51894262841/156250000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(296933048173/400000000000:ℚ),(128440983919/250000000000:ℚ),(61556312269/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7176927133613/10000000000000:ℚ),(336502401717/625000000000:ℚ),(153912508377/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6123573834751/10000000000000:ℚ),(128440983919/250000000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 103 20 1 :=
  .split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3161188380061853124197110319131724068199753944517199908059279944074061407577101824164101470436721918954476191517167405578060177614434376085691914934601450581863745037229067005246076981182559255106422087518671229068477295696263994651879956094435584 (-45511914768310636317/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3160970184917696108117294120103161151273381660337649057981313528446298933853479018725061557766782262691802042154484973175096698073616404335602756709363560262463989105346060708057678894085230279056573977931663861256404464623890581394286735955128449 (-91017541977674133/25000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3161488518852126929678750048659756127846823464505402264109863289038118010836698621426116220219072397142015758720656773354340697029877299737221140902181825527374616894503475261816478123626913506051201750309764443488391552670223770725634476751483139 (-227581170060011889741/62500000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2866949089510684312186620636437973548024254983545991230729796793081645163626054871775239992666437983273421691435926163481693824210876696965117407335088255760560220077388471333231020956013625055108071843432040006412658477278167365686733067200037124 (-165102891750342051/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2588894632803995851314266172700455547388223245423057938238890674927967441642474791306206683884858790517248154899788157743889352539091894803555922532095994118761461154027947811589752574220850763853940097280814048510521851123285149937318115746099328 (-745450980446885937867/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3160180051254331476964851969169613042635172797780617749505045105148488398015883113993848562346689070970610823799983567996069951528496321108790056108506310193725386315668083421479390596641668818270111760392546652405626160127564534273230826710700160 (-45497396212761609/12500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3159726912789140929417424403636930638438564281513970228556653000030396798067464277362081635246777098826461462630053657801290705277307734536470270074734682599228048690364297070638576972133095049716011886973570206780837442931871317800142219107004681 (-18196348868283693/5000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3155053103516457069146818733015807703504765878005243897011848500701091044291375742995964506290700591694694755802162893021832193656704150087645099290658510383460293246361073021235964253707001753030906205351642580622826829049366995752403419940253961 (-454235827945647759981/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3158950610046337478945574880619712311679001662700220614175597274138156031495896851605009125432270132343618700138229993827750802771022590300470064653768310383358266486500971557485147730938744094332836999260930454566009005118282410023390216866038026 (-90959390648347197/25000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3148035409029821722006009823641306205451051802318274764370666289386640541461114347212875634827457385516193303134784789431507467428066057847877023479948593386138334356876050392572855411087858803977163116512221170810543969304609657645837594359873666 (-453225482417299146397/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3137192566388674000796602378160223710218226612627262122541193156313849016735861415260798980712171051762141164204305083402708024387271559292010826928682693228280119339090833339611010848588867593500263685938572847307542699005400473395133053763531022 (-1806657706884650347227/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3160278222138696416182704651443347280486320984449235208470947614385163485374763828390615578570293409820961485915476740380104808781891599118331826576853167290977721466803369907722757040525578363932151375198035745197600724806362734055576266034970885 (-18199524052699205097/5000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130619440926806284163814178904973318490476304772893280669227431986323841565528023801785704191468982806566180780569768443618247016802572023330306905787413635098399055931769657738042610217675344579391716622791047388632695636787475158257950654582912 (-180287239942122309/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3022669001753060545450710329151363924133598544848139000884426903785624780337837207303646948998031175790775815076237479015677256841024046783337243213984433635878190502188202037123288916185424459210934349091190460472088054932122362115938203994849553 (-452670235863840489657/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2968220105695605490867424506906284967301674931958671523566934026516730423743078888528452506158707886233453768699805710981572856278089100951707868095499338143697519652449508629008348313173557198707247639368790258785366423571016769527391333850333314 (-18174746028233619483/5000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1855924528778690609627871364261138631460935007235252292295707562380843419344891121347592842878887684309076857478007815420551805407299965418586777612889715426043736212574597272492503879762350929401480220221613044475449349379336228832320640258998547 (-182011837216902952167/50000000000000000000:ℚ) true))))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤103) (j : Fin n) :
    Fin 103 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough64 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough96 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough103 : ∀ j : Fin 7,((localReplay431_model.core.support (localReplay431_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 7,((localReplay431_model.core.support (localReplay431_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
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
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay431_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay431_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay431_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay431_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h103 : j.val<103
  · let offset : Fin 7 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay431_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay431_supportThrough103 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed333Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed333Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (333:Fin 409)).1 (representativePattern (333:Fin 409)).2) : False := by
  rw [show representativePattern (333:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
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
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(61/20 : ℝ))≤(((10463061899531/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(61/20 : ℝ)=(13620/330559 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10463061899531/10000000000000:ℚ)) (p:=(13620/330559:ℚ)) ⟨3, 2, 1⟩ ⟨10463061899531, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed333Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

private def localReplay432_supportWords : Array ℕ := #[879371709004139648238420895925318658165361772628922591182831538668735677644024012578064732009118652910435355175420529765170840391971489028750087114322954009391707853569417597803722351385905216379283689932591185647216703990265412325565833385841908576171797211140056274763763424492508477519338131551905523617262278434754788444427091163174795672875540221717141389063117344681691502414402882500831024684844676198499485,
  874422542927997260428651127316500238915974356375715531302273560000027012515465536321157114319077409061012607966590783527352622868671288589789933325779619322408963746172714255259601711420019654856710883271091626609595673710565923204177974605604387707898903137090901639745440667580752338338393573657270882759870657304922800494222513277720821219141169920686117920466846625575196925344014742538642485406176666001883524,
  1143230768654293304646065308384666856552510631279583118919880510835911692760689393126008372503558476549475470822461253918165583619949348210885471022199028128080790178578629633283968075450979648159309583916207944677237776647641413457785428612225437646764627248316946535736698330335692624047605896866313533442652741406554390040206653303544167667833749747720111214227338490186549630789194796459451018337322943783910478,
  1166759933441939458085234051321718769889834187895666456803484895435371692136634626771167683536524990905513445508499216636997944791329659003840494606792093286049671930418194563125937794732137203620586797982888732139669944607106252686392195678072778642296104900390082934111630053822423611153872382648783648020998241656404269251497140914252573516878932183083773853527757418964821887938402132226881442128697877928702386,
  1140407411482351784847328629109674841961178690237462754388260365438511634724893610403099193029058810536771321904242763286889235290409590508030625447680408396081365312077793029832807631352378632179052231543761601712882700552425112098179615469689649285703206993400684159039604443978103222203447108527380347990818626052617999989125247502628366712514915819229436408056209564285827470541535110196142115291287869944793682,
  1228499653079480636011458122639524199337196391798993102077200739006793833551442538391058208745726819321405300531404537583473245069477831112848500120716737889080901050322698071204487133924653995185212486629112140572227520075778850889269475809405475867824702981196115458298349396936574579966118830480086213840500544306457684284764409111701754123740782147787458284813068418230458966726120020267634108073460017452296795]

private def localReplay432_model : ClippedChartReplay 64 96 18 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay432_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5767916499/1250000000000:ℚ),(1440277089/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963969311661/10000000000000:ℚ),(41798604839/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(2565935076217/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(987367089967/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530808363297/2500000000000:ℚ),(641360465669/1250000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay432_tree : ClippedChartTree 96 18 0 :=
  .split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179430843344437704013146528501700460425672445095800501638151520471519784210906600067750769899993458177262783859189258799363885953768639957574739882127586934234299594851260775213691352824799785470389151304407105214683969563472046309328661540045056 (-915491044307679297/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3179391877135096006106326651542000456418301613340391596024333168422744906463148253986755638128032227980906322984066562860887152160914033819269998686475627182317271491186422208247771057343446707038684092397878636228165480696521620166894571246649603 (-228869951530694877/62500000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2889671234286388522253185909100676130874183476373291411184653153213830728899360121629683191465425413869102731339170617013534451007298798609286521227580683719568418366735444211663826802843051433216262163819854844225980537949195866785559300541055233 (-832057129988522313/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3175281645316647143264972709483377215009910301798874670897282424788500901063629862645620570093751135277449661236356288166091691302368418902793474032887102007717448296440573466395130053652985973715618876590329720504652594048140102985873750745481473 (-914296318638684429/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3177040464357976058542569095523638548050315666935190432979673013035151059102321254228163064275544220054678338221672495737827719118772829798145298037146224038783725833797218649610084267454694558440037412219781423474859101185156404925193942296363271 (-7146896366230919373/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3172388664742306745332747163345372404959642584613092934702630673469831250667125491901709874980865140062813607351311999819465943173068399545577038886315049168866090127150788378225498010883587716006522868593434338984592904824884050485656040168423687 (-3568215969270171951/976562500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3174472419252581546035733181234557549050111154212153793771254233394893683932999402381294083660624321981374316924400580316473189760175299447669657512274772738435925400042659424600141789961753394025744402522672748729417584342128589429158010709147906 (-36562531846245597/10000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3167706364169993449763657946191964062768409445025938455306152283807810192667729305984057397406570813413225564998693272753484063625210614035185065422002125181659087765086580379742866333346432854547545931875497930149043301608526056203113195445796994 (-182423012223713244789/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3160912621199349626383732256897873801579189111156702654910024086922326967256333504494887490951074641513187931597006340851078348705552447677582336932402691341079763182104039537051641317319551104776786339896941082739771299923699159912622793275781387 (-455079423292414701/125000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3178629170890472094866033624937467060983751507720374926341767557539350900441846400450360250693149831153591687340868221264303794173377977356561946562396939183727985701624622016955203074491950396680621309898721555764155926088751307571311347562512652 (-18305204074994810319/5000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3153187023211711267761652478670791007434496836486363942987409691139693864947820096620079898984386210499040432354702972591337786556867427640681167634870542569864029545384247297298751795095993852401426050462725061527079865551699585167537824278503552 (-907934340314429847/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3030651500624884967872307276764343195707582095868216344390450781003303647430139631259426893448880073576566494660249742531374261632496813836174199130337154609606282774166391002393408333856045215200677389465285809860162446393131375515611569764004111 (-2843384255571795063/781250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2978321939185967212885950461050397755483725813528795603441657815555459955411778848789116728849850495263878187185882659526907163604007633308916991124276544095502978547985010642138078971632131636798598680073926130971874850382909608171483268292083842 (-453178168932933469869/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1983408629717312436060568234651596478181579654422388055224603585385248192124464125511822732393314277671475343133517455203495069361678780370286898524236510595015155681391834624689957088163958378328783564190121942205719190596349105705059453126365313 (-915427983094650580899/250000000000000000000:ℚ) true))))

private theorem localReplay432_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay432_model.capPower j) (localReplay432_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay432_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤96) (j : Fin n) :
    Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay432_supportThrough32 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough64 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough96 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_support_checked : ∀ j,((localReplay432_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay432_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay432_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay432_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay432_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay432_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay432_supportThrough96 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay432_tree_checked : localReplay432_tree.check localReplay432_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed333Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay432_model.core.parameters p X localReplay432_model.core.orders localReplay432_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay432_model.core.signs i (localReplay432_model.core.orders i 0))
    (bank : ∀ j,(localReplay432_model.bank j).eval (chartPoint p X)≤(localReplay432_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay432_model.core.orders localReplay432_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay432_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay432_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay432_model,asRow,Row.eval]
    simp
  exact localReplay432_tree.sound ⟨hCore,localReplay432_cap_checked,bank⟩ ranges localReplay432_tree_checked

theorem exclude300Mixed333Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (333:Fin 409)).1 (representativePattern (333:Fin 409)).2) : False := by
  rw [show representativePattern (333:Fin 409)=(localReplay432_model.core.orders,localReplay432_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay432_model.core.parameters.k:ℝ) (localReplay432_model.core.parameters.A:ℝ)
      (localReplay432_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay432_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay432_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay432_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)+(localReplay432_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay432_model.core.signs i (localReplay432_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed333Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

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

private def localReplay433_supportWords : Array ℕ := #[622009654471586500587976573219547857788292248470701634420298361333539828190063346072888247439391430100328523901276858199395527924559134303136696024397724775320734773062439396013098212513390660483304531588215626224380359831265405171280318800113284834322895199023996558392136422890182282018549144716614316846603310438210311206561901791084917070561298874665978396602908535774226768455336833651431401842097057021161010,
  822093876229710052819514455819889843578682555116103320562028621366897296306288138793946069767554322018109152422501673590815751842823092797112464636929213619082214396750773508932086210492081094401973677738209452953475161699657435912339679065437166932861058898862322316690994333472739846460890526163668761505351888531052742264393901547883220835377086141028174062738798079825856894194136165038451893837852531113587842,
  242966842289056199281837614685168486923725417972785471151708070284771658207488339567408623604124731715245264604772313055280809740815633726937184464857464118024433918675061882076172409885112646460789531833760996160521506104133029775952812799073943568158364814767358117817817104492421938215701787550918303244585508951570472248200752687663834428016445456393830516606646986092235400560411808954801105875421300782724137,
  705948666752424104462265177181288692868059727251058381288594366139965719432049505652862746251524615380591936595166631943301092081131242892800403446930840192453852655690957556738979690890866644946566674426633688304944337830779773272446401294451244037707390317855699578142913325056208381025676214497485793693390974745282616370020393307076861408313480800027077119806888454148636390785381663678257979207740995798568639,
  213109821136991284716859336551064352456072915412065603696035097610358096389437573295052879962761181689299275533032606548126339453372241958714569978845505603559781004679856420208382150080099242066429734192996237553646326059873923027985238968153684772188369132912509380685275483937408605281761137660989687374827448438729306269004512803218026447141690064821727657030941248326111459373928470415494288387032774405633324,
  907969118217368534907062601289255894274420515930176249517740646674167216162138602535150527938706518005709723780851673110786727908359485987190902521618011364540249842926393339419410533317238335025622968370625849245511537575189060419440217176993819596220369600384184398244462557704291592208262284537325735411502561007466251964009456610709212575004187369549576481945664654872022256335151384581058949890208457059188715,
  475286585835558195281351718385698497713830088286307205858857324145622520699468254188162814824511300189091765173539369087704054100130228671503359681363250709084959622318735614983652940556609782090705376320434750925932057762658059522918326282732979221907353263808572775940933697612109292303905592462510590267897995672337461437669194897575383476861381714135314715965855061381767458303211842192827815210479739476108365,
  1432796242751452320224134333451945531220092962525619]

private def localReplay433_model : ClippedChartReplay 64 114 21 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1477104287/312500000000:ℚ),(2950654199/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963430544831/10000000000000:ℚ),(21238936159/625000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9927317571097/10000000000000:ℚ),(19647711513/312500000000:ℚ),(2950654199/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7810297803973/10000000000000:ℚ),(643587486197/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8724031337849/10000000000000:ℚ),(51894262841/156250000000:ℚ),(99325497443/750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7176927133613/10000000000000:ℚ),(336502401717/625000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(296933048173/400000000000:ℚ),(128440983919/250000000000:ℚ),(61556312269/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8724031337849/10000000000000:ℚ),(51894262841/156250000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7176927133613/10000000000000:ℚ),(336502401717/625000000000:ℚ),(153912508377/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6123573834751/10000000000000:ℚ),(128440983919/250000000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4493103763/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4493103763/2500000000000:ℚ),(4493103763/2500000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(4170481900241/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(4170481900241/10000000000000:ℚ),(4170481900241/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay433_tree : ClippedChartTree 114 21 1 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3161437909664458553881542292015581954014051083064143861168021370972549777043887168450978001591348039002473139762974274995098507663325778370072120388710484060547732718439052391550840179797229915235621868700824443387092950087733816813972904120418434 (-910310139539910590751/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3161562075386340211520362140860702462983457196624235842396648044229215299343778812288503431510698696568969715405778018801356206376047009223546786704940933751390397900202996157870620692275198397494141350935140698300146833150190328802974009922764929 (-182069170400760147/50000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2602189038673413008591414893358624322500124806578175555026327899358857655302637784076011268233812132182477155019723341419125556436387321151569049424194808337805357745056687070965337559310551627241910770355686963134100382278876977530315822265090178 (-749278980968932742991/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3161464711956847058637296588787150049590175150333717881209205183622550609905433504798507036641786964372099569456924008054050861592472010528189713128570937892468337318576779624467261929805956690303832412627380510132229515257519893525714454935896194 (-227579455529605574373/62500000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3150494030976494674024747216461390255266276331806231862346730515522098267714330679413627402226622454288483097541024781294505447181730901050539936012009970780031834615088324155881770310704452145391016112406584258011933403424710979061036681222410503 (-226789727309502229191/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2892478650691151029757743287008901055988445844576162323220977363043498930781495440038413176158938363171041304451734460865624451809275921951153932170456416294204489076688709314111295093391431211025908601488614397402763734856310898760076288427257986 (-166573102063243281/50000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3161327053924512271029212653702223967842614041128162641114513449832836692155495783420883033321933606485722174418612730086708633304182122877533334919301270925675016607648159015176939478817734694463443931735058591325306705391533907953211984910491778 (-36411126983928633/10000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3161508965693259093687204977792882582496208706813766112940966386419150224967498308565884427078333587110366141561024341648939883693062085460040971458943168763910153711842585395485941867412168731934413219168003842371961865955007306049357754152808578 (-45516529356852278523/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3161122377137740607381412254746963355224689121670679914954032496651533732314870841613178147951524832675873828135627357650585985004887821193311016136325276690190199120318943037584898089364087214129110800372034671890182228985867449046997951975325963 (-45510963719508117/12500000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3152028481750930092392588588101893132804458023543423725613424213363934953165146553883521695081865312041135568178489437396285864067403596654256224003518753617295433050449786195335860871782987225202109211578795759877313189037570112103924657596293250 (-4538003669157061469/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3140561710915543851590104270207978276158632853154646835873066056611798853882084334806996581424391381806557589547156216810473994065168868344772091534531892910495217686520533929420937872490343134060098316140185257089663793030557757441411083005218946 (-11303737053705279/3125000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3152749825468524174079400565122251740208705143971626850991641475118900998247180276173274808782747442567307892525771529227352353890066645078925440452547826540821014831445179226422764607133456694442280597014316227097308143046873302328276987876802829 (-181561692350530439/50000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3135514466787687393717260573837524066152331206773661885689322524353628149470217177086760998920526306965104408878941906220005912051012713643125229878986622619314893171144720448299721106443087231863765809723771290704659797845316693832379026117259393 (-36113826616721247/10000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3044718484525917492098373248828492615936585392707032686672401691070298083543757750686051364837047380783635576854962093543591915211016418743729565501212314100378820272051092045684677869233355367569337505810918450170524479680018447955108721696272658 (-90580231994531701341/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3100427791592775697025395314745667066581697193493813952347260115587885427715234500177950132319963510394416760604594655024567499793943092164630994213039226630287650114944443928438811292296038739586700633063733699772206422375201838865875629082632321 (-89274274104961833/25000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2405347429329603015998372631745939680439218511684056891950918773953873206932879488475663915517675505951403163389564349578812261578854183154864663194293956618967459975623701099717295556834877738842386498647497740777124203169407529862004864663224589 (-71830300733056998589/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1213721286545873094590350458917991312290957481996573516291400714544193393036471791097080088742036603651159147395872634315693269517599567887652249045853817266888730524405372764512414369381387381954619816302598881124232838377553029772712263278932097 (-908669073406894597089/250000000000000000000:ℚ) true)))))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay433_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤114) (j : Fin n) :
    Fin 114 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay433_supportThrough32 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough64 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough96 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough114 : ∀ j : Fin 18,((localReplay433_model.core.support (localReplay433_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 18,((localReplay433_model.core.support (localReplay433_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay433_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay433_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay433_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay433_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay433_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay433_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h114 : j.val<114
  · let offset : Fin 18 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay433_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay433_supportThrough114 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed337Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed337Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (337:Fin 409)).1 (representativePattern (337:Fin 409)).2) : False := by
  rw [show representativePattern (337:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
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
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed337Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

private def localReplay434_supportWords : Array ℕ := #[297374943857933948813685143866962598197814605330082591045947644324739801315519195937419635042083258037602843724776055731520714914464002824499739259587122618448606262415817790166916836594074303758628795151989156907011556307631616255260103462159297558097680607155852698390217616750051794169334200417618584668817762459845514795712693509169700956872418518014073179110382958903678335132724940857318067547155993312877584,
  230539752656490541382640262596595774181238091145641834172152641963709622831591642306704067312510321113792534623620823480136462584997199101702259720257401597385916319910731702541584495294596078048260706848751084328634851002841623841353026825665019388828582439325793112721881112365352668681925852070660766975857704803708486308392590622871088607739648608293182475434310204972051620410647639007637664356506694605631548,
  210645192839645514584906425378173777945383722965593093602241081503461411289820011385943828109916427962890096068566521738478476492545266090824544708350856428847992737139645746859675413659556488899426985011412633911827867275061742508077889585171003642704532358033458615983761239419017990430936931855725852980316903024679170647141826401629031162941032019293798304577623914539206029604187858075159318241505359122473610,
  386079057868594079707011275727730236945772961164189988692512125520380361310949718811507178794185436520426998626461404228616917052157306143709932126456176195254736996425419017064775617935592510815540972872501014038616677057651398554494782365964551925108639374756236696539220526184465185778580417465442293740017093456855400023393344756438907482577228497950212723103161011662773015058738999918181595819918630524907813,
  430974568219578933201582867145536336949533635351696093843414611464439804174391554908320652753082403689441322426507745628836052600584048254370331776619334902360696721816777511023168898648281401761842814833156323374809307237016477156039334406471091411901341498879320834619313050181448043035194804544144638793857567550441435041066863013168373962485377292602581777771521933499269175340786272409216360603317462478879696,
  392975544569303082796998186085180026082308156859671769361276092092509479037253979872992835598106013762960594804489157712940049825748710597697516517599097081185766022463221392451602047154788297061313685550400075045950694165442847749900015578006727836524081956466115140653513949160170796258633616488036674881507589663965553789061795025495926173614839758151324804699532381916717583878497770621947606039348962834393,
  635249509925219284606374496778798330193920438384237419601701661633563086901618585753179753410343159576934079376878628307415875832734795921967615301108413823630213693831241626326323404072226630469508047838022876852279850844280882782195925467227417513584101501010143749971374695530526775486261069436875541240893394666833623006488011088289769478361466984179536356854040674526644482449859221990369760213854312044757045,
  8681961687326466679950048016137340202577540423555513744541562624800032993100020835530834395771313128679]

private def localReplay434_model : ClippedChartReplay 64 116 21 1 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay434_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5767916499/1250000000000:ℚ),(1440277089/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9963969311661/10000000000000:ℚ),(41798604839/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2482095553039/2500000000000:ℚ),(9673213043/156250000000:ℚ),(1440277089/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(2565935076217/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(987367089967/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530808363297/2500000000000:ℚ),(641360465669/1250000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(8801274049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8801274049/5000000000000:ℚ),(8801274049/5000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay434_tree : ClippedChartTree 116 21 1 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179138544680509369002206821059711849905766097203205729389269477624205259823600593579664319981730819035644175867238152963563827785422782920801878767990340159673751806777003538815881104733754119851889442694236472646657559817321099940618056287715456 (-91540687681781765337/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3178853278688052816144136937156769467840892162338456985081058962529430712610287822616468517854299265062883352926385467924811201263151007704774454755755230959053113290462508329214669747729316429308765655829025492601023520144268088247858451800039553 (-915324726205658403/250000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2612650684473837638122742806897863923004383511707101454507182028271829587422489706978151920852142859224346885585626018783869550847880307769058083567944466478911190489246291192679331875697279652594693662857363407401000981696675390852800529817251968 (-47018208658478721/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3179333922712778515172626323791581306633242432421980336542451669260658754693902519067427076500183127483012330738899919662478048671645735848610492740337876067597961906759635643396672082996863156124318610263509507376686064185153139505824452847689858 (-73237049616118231659/20000000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3168599669728548136783652325314638851307461272094395897210983766158547221378526665643045549878312266277791811548220333665201234884487493801969015985980744048286425801455146235548110216884853752875122624045767867787254904775054053022073620155183367 (-1824744549329019845667/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2864479059008066241323260984643770497249365361917425143944424764997774954865980023628269246477725191223023603006388833629060849149225561177165265089372804004376788654199890928911352806511779953113787728229871118532886872778789696156199672769798274 (-412401625575741831/125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3178970828489363139140294402514961930032297666726347792399458965902014779584658825323262273288995750172653953457892323562526866525962239588364989542034737315864503928264724594982021976411968186787133357385621833411542027660945289471508152390209666 (-91535860142281831737/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3177970313761254638524264434188124743118919828683638798465223971765389355833114935710451906748767690396086877302690006267645754939491182116063179544975991000169284322968243393163709501530016812621893601777333312305202304641994449370200662498582658 (-22876761689198402439/6250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3178616277659440326757508337063652525492395797393116020445936601674195870284997495206434475918284461565996888919059809732921278654136122402720278103158884188447745039192346531852588441930729528166982815627233129578131772959180530034958406601212171 (-457628241626952471/125000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3169797151351740332980245993615496180474386626156713164220065414481111170683147012496493188651610123804085038436533861906479041711748372261608558613470960204782285853572484801908609179051087610001408011524747677093893423287724326806609442269253762 (-14603473476026449767/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3150182535724140568526880920717957553531888540007997928670921993466812008183924851363485604381127249966177261636982634251445337158338708204597416583032842737873243694650935813157075667881094968879751811741956415903250223479692622955338597487149318 (-56691826829656329/15625000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3177744773382448951721613562764423801069818626995309157244328407437340774185615456934186034272324715837888597618916544203419906301977454448199643415467253877608890988470434263071915571013219709419149728324607322074608290005836013974994488023425292 (-183001104753655233453/50000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3151954690794334673028235949645573271756096564112499228814532202566266258163354232881036143987703546960508199148682298723550207865770529899296772050734812390738174813744861015884170381471410294678221857003544432233381159733298614228172658771693698 (-181515898935527988129/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3047876570767827385579358501765331631903158173897881215562265067774330253941718525375158319375882454486255684785361962679408505901045314935014795182812947061350899232025440737114550945211017332842327175761238244805610301889303506247819280376738066 (-910195794527582013/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3113292318906722943109470350561952458637522399753376676321800628181772688548087134393829317447876740669429882070465640791235781002806692439976581175761872246312325125112417778479146006640180426182347335199444436701138221284089995071030549265277057 (-896446976855551629/250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2487055533045710482329727830147084213994531909136356053158958901815646597434543947829952925667739801929042759704721874884074900529062307315754234293341537671746067317214154109056336574876142494702292146616600079354867855008422350046366042107216141 (-450612709620505836139/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1339009188371459423674484202877607023545572871423195064784146308522074052263114475541992069505105559175850714197534444732394992275305424984140240395333118828197984059610327980861861492477866277034181464427223474777634149880411065061039184507965569 (-11420694315251430171/3125000000000000000:ℚ) true)))))

private theorem localReplay434_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay434_model.capPower j) (localReplay434_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay434_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤116) (j : Fin n) :
    Fin 116 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay434_supportThrough32 : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_supportThrough64 : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_supportThrough96 : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay434_model.core.support (localReplay434_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_supportThrough116 : ∀ j : Fin 20,((localReplay434_model.core.support (localReplay434_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 20,((localReplay434_model.core.support (localReplay434_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_support_checked : ∀ j,((localReplay434_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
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
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay434_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay434_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay434_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay434_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h116 : j.val<116
  · let offset : Fin 20 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay434_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay434_supportThrough116 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay434_tree_checked : localReplay434_tree.check localReplay434_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed337Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay434_model.core.parameters p X localReplay434_model.core.orders localReplay434_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay434_model.core.signs i (localReplay434_model.core.orders i 0))
    (bank : ∀ j,(localReplay434_model.bank j).eval (chartPoint p X)≤(localReplay434_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay434_model.core.orders localReplay434_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay434_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay434_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay434_model,asRow,Row.eval]
    simp
  exact localReplay434_tree.sound ⟨hCore,localReplay434_cap_checked,bank⟩ ranges localReplay434_tree_checked

theorem exclude300Mixed337Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (337:Fin 409)).1 (representativePattern (337:Fin 409)).2) : False := by
  rw [show representativePattern (337:Fin 409)=(localReplay434_model.core.orders,localReplay434_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay434_model.core.parameters.k:ℝ) (localReplay434_model.core.parameters.A:ℝ)
      (localReplay434_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay434_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay434_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay434_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)+(localReplay434_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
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
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay434_model.core.signs i (localReplay434_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed337Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (76/25:ℝ) ≤ p) (hb : p ≤ (153/50:ℝ)) (j : Fin 4)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![329,332,333,337] : Fin 4 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact ProjectionCase329.exclude300Mixed329Ordinary76d25To61d20Projection ha hi0 ordinary P state.negative chart
    exact ProjectionCase329.exclude300Mixed329Ordinary61d20To153d50Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact exclude300Mixed332Ordinary76d25To61d20Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed332Ordinary61d20To153d50Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact exclude300Mixed333Ordinary76d25To61d20Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed333Ordinary61d20To153d50Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · exact exclude300Mixed337Ordinary76d25To61d20Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed337Ordinary61d20To153d50Projection lo0.le hb ordinary P state.negative chart

#print axioms solution
