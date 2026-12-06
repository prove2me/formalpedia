-- Prove2me | solution 1 for Hlawka290.bridge_pair_239
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T18:07:54.477279+00:00
-- url     : https://prove2.me/submissions/a62e443a-ccc9-4222-b555-ad45f124d0b1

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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay414_anchorFacts :
    (27331/25000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    scalarEnvelope (3 : ℝ) (841767/1000000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/(3 : ℝ))≤1 := by
  let v0 : ℝ := (3 : ℝ)
  have h0 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := v6 ^ v0
  have h16 : (⟨(6706111737769/10000000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) h6 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(19390962229/10000000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 ^ v0
  have h20 : (⟨(79999999999999/10000000000000:ℚ), (40000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(1491130648213/2500000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 + v4
  have h24 : (⟨(26706111737769/10000000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h4) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v4 * v18
  have h26 : (⟨(19390962229/5000000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 + v20
  have h28 : (⟨(80038781924457/10000000000000:ℚ), (40019390962233/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 + v22
  have h30 : (⟨(3991130648213/2500000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v4
  have h32 : (⟨(3991130648213/5000000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v24 ^ v12
  have h34 : (⟨(1734257442461/1250000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26706111737769/10000000000000:ℚ) (13874059539688,13874059539691)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13874059539689,13874059539692)) h24 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v28 ^ v12
  have h36 : (⟨(10001615652471/5000000000000:ℚ), (10001615652473/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80038781924457/10000000000000:ℚ) (20003231304942,20003231304945)) (right:=powerIntervalFromScaled (40019390962233/5000000000000:ℚ) (20003231304943,20003231304946)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v32 ^ v12
  have h38 : (⟨(72471181841/78125000000:ℚ), (2319077818913/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3991130648213/5000000000000:ℚ) (9276311275648,9276311275651)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9276311275652)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 / v34
  have h40 : (⟨(14417720529247/10000000000000:ℚ), (2883544105851/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h36 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v0 ^ v12
  have h42 : (⟨(14422495703073/10000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) h0 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 * v10
  have h44 : (⟨(8110490458623/5000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h10) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v0
  have h46 : (⟨(2703496819541/5000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v34
  have h48 : (⟨(974299127017/2500000000000:ℚ), (3897196508071/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 - v40
  have h50 : (⟨(1116455894149/2000000000000:ℚ), (5582279470753/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h40) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v2 - v38
  have h52 : (⟨(180922181087/2500000000000:ℚ), (5653818159/78125000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h38) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v48
  have h54 : (⟨(6102803491929/10000000000000:ℚ), (1525700872983/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v50
  have h56 : (⟨(683278614487/625000000000:ℚ), (5466228915907/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h50 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v14
  have h58 : (⟨(158233/1000000:ℚ), (158233/1000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h14) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v4 * v52
  have h60 : (⟨(180922181087/1250000000000:ℚ), (5653818159/39062500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h52) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v58 / v60
  have h62 : (⟨(10932393629711/10000000000000:ℚ), (10932393629773/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h58 h60 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56Lo : (683278614487/625000000000 : ℝ)≤v56 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.1
  have h62Hi : v62≤(10932393629773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h42Hi : v42≤(3605623925769/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h42.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(8753/10000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using ((by norm_num : (27331/25000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using (h62Hi.trans_lt ((by norm_num : (10932393629773/10000000000000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo))
  · have H := mul_le_mul_of_nonneg_left h42Hi (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay414_rateCell0 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(3:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(10/31:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (1/3 : ℝ)
  have h18 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (1/93:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(132347723033/200000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6706111737772)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(15746571363/10000000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,19390962232)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(79999999999999/10000000000000:ℚ), (17148375400581/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,85741877002905)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,85741877002905)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(732832785509/1250000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (5862662284072,5964522592855)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5862662284072,5964522592855)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(532347723033/200000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(15746571363/5000000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(3201259725709/400000000000:ℚ), (85780658927369/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(1982832785509/1250000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1982832785509/2500000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13713557464379/10000000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (532347723033/200000000000:ℚ) (13713557464379,13858677919320)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13728286767736,13874059539692)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(4890063501793/2500000000000:ℚ), (5117640814427/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3201259725709/400000000000:ℚ) (19560254007172,20002624084256)) (right:=powerIntervalFromScaled (85780658927369/10000000000000:ℚ) (20002917683291,20470563257708)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9256540255831/10000000000000:ℚ), (9298817464971/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1982832785509/2500000000000:ℚ) (9256540255831,9279637139087)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9298817464971)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14098435970533/10000000000000:ℚ), (7463622517673/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14253124614263/10000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14253124614263,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14253124614263,14422495703076)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16030489253661/10000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5343496417887/10000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(962857410731/2500000000000:ℚ), (1971404448893/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2536377482327/5000000000000:ℚ), (5901564029467/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(701182535029/10000000000000:ℚ), (743459744169/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-223294398799/2500000000000:ℚ), (-176272071821/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-692212636277/2500000000000:ℚ), (-528816215463/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-130030167563/1250000000000:ℚ), (-990065908237/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(4894897620021/5000000000000:ℚ), (9823073502541/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨532347723033, 400000000000, 1⟩ ⟨6676527934443, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-2172662968609/2000000000000:ℚ), (-10779861148279/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-10092241661/2500000000000:ℚ), (-1311276473/400000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-10092241661/1250000000000:ℚ), (-1311276473/200000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(55451774444791/10000000000000:ℚ), (29715870150243/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(55371036511503/10000000000000:ℚ), (14841544119209/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(166113109534509/10000000000000:ℚ), (11502196692387/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(19364867513451/10000000000000:ℚ), (11497670470173/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2599793910623/1250000000000:ℚ), (1074604233831/500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨3201259725709, 3200000000000, 3⟩ ⟨85780658927369, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-2127217163169/10000000000000:ℚ), (1098494827681/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(30702010909/2500000000000:ℚ), (206261738403/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(11824663491/2500000000000:ℚ), (16265012349/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(23993448171/10000000000000:ℚ), (47994505909/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(3028595551107/5000000000000:ℚ), (1537142589269/2500000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(133432688931/156250000000:ℚ), (4589060816857/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(865264398511/1000000000000:ℚ), (13060304498407/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(7389091541093/10000000000000:ℚ), (11986906325973/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(463317811829/625000000000:ℚ), (6017450415941/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(1286642146571/5000000000000:ℚ), (348284579939/1000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(851382509161/400000000000:ℚ), (5846080077489/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1722520251247/10000000000000:ℚ), (-861260125623/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨841767, 500000, -1⟩ ⟨841767, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-513700547761/5000000000000:ℚ), (-1009855451053/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3184943396119/10000000000000:ℚ), (-3029566353159/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(2:ℚ), (21/10:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6964709098921/10000000000000:ℚ), (1771429205723/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (6964709098921,7085716822892)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (6964709098921,7085716822892)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3184943396119/10000000000000:ℚ), (-3029566353159/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1982832785509/1250000000000:ℚ), (1995565324107/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2007823995167/10000000000000:ℚ), (-47442169591/250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-463528419783/2000000000000:ℚ), (-281704188993/1250000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1982832785509, 1250000000000, -1⟩ ⟨1995565324107, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(245809516777/10000000000000:ℚ), (16798212611/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(158233/1000000:ℚ), (158233/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(14646901343/100000000000:ℚ), (294275956787/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(18001738707/5000000000000:ℚ), (30895688053/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(18001738707/5000000000000:ℚ), (30895688053/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(24582847371/5000000000000:ℚ), (690915489/125000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(24582847371/2500000000000:ℚ), (690915489/62500000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(814215839057/2500000000000:ℚ), (314199648913/500000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (841767/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7463622517673/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9298817464971/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (851382509161/400000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(314199648913/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(841767/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7463622517673/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9298817464971/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(851382509161/400000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (314199648913/500000000000 : ℝ)≤(851382509161/400000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300Small3d1To31d10 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    1<affineFrameK (3 : ℝ) (27331/25000 : ℝ) (0 : ℝ) p ∧ affineFrameK (3 : ℝ) (27331/25000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (3 : ℝ) (31/10 : ℝ),
      0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (8753/10000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (8753/10000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (8753/10000 : ℝ) := by
    intro x hx
    exact localReplay414_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay414_anchorFacts.1 localReplay414_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(3 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))).trans localReplay414_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay444_supportWords : Array ℕ := #[618096564128238349492586662173102233067590529539268242935449922043816997432310656563789614151382744819024223667437951862947941071975480804461084669198695725347549012563917032959473889771593825715340676103427483353061385101144292914042467396909255695087324623388690792162003741569877263570181812908163076624955526586858724989929564948028105770329348907335172106910995130957413851389343990910906893588806545191732842,
  619726380401420618810153415764993492894860166915957085879886802412488397769819244488061726193736273376412901208504618120053740259429364816112177874955977487804985730385815792508234852514543925228296127367993001379755404322250313646279993935573659620658862898822054510171506403745977268390061396707544007483655173356485859611531183227324282578848532321576848330816441988812681404438932398133756316426591312923248476,
  251421663249397997682340069265583209759315601370442025011030079426068601942055072482125152070304289419384350948731405048367319885139331915579770901674378769371868606292427932005550113953370539318864564646114860022110521645345513927521966913847336285430714152742883265004702021527762352139318086372220615654157428807266886268367337006866161347365035077606395838892572036608784590395664374579550348156174795652521792,
  538951529680448940597632533363963813267008587459096111606099913274473613337837766216853781678037508546353741955572596855483225127879911340288336130359604067447243408187609605362960916329117534589554184606074]

private def localReplay444_model : ClippedChartReplay 64 56 11 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay444_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay444_tree : ScopedClippedTree 56 11 :=
  .split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 942636024939594246492724769790654400821317857841314138678462846643641157713621554129988153430604207930643756398347537651793581125828022063268793602961831814920418107102704020817076264977779270838048604238956281227427783309161504877016662491922688 (-1775877920348241240609/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 877242781349410513138194713637396763034592822560994467513787696969324052702947633521773074573906965341333290536654969346111236764354632779054209429182346159953788052738870511788191827146329559741657193803436923903263141113451887138086447678976130 (-2712449297324337667911994281/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 706735140567827830886500420833477598371721123408954242269686205375070856805731726347676866680812996824513226639503372419489713533361447715579799662294638037693465413501163556104150177575492936570839870071784863336640699223245595662032548869726338 (-175991330968547547747/50000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 729452440614296708195850123388555730332208805825866307290723623015364396203759290794611458169652886848060010427877807076314839639465111200776229384874074858336749838985122592100956975392193280553616336483497728616797734731266490495591033737183488 (-2707281584485375565197960333/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1392005473112870413918844847309156988364311705486511019117845838718396462682195583379582164505313360241125805032066094650322400196871797979559770683919743473672739746361566529124657491449092051121644703693148052843829416734063901618157499931074690 (-27089533085480135359712823/7626505000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 668568337596621676937562718116282535349728032109422151271104470214068023931391492112887885739279990368742889162145844176650737612770283310640689510706929845021460916485144361012183824618030363312506617192498005947264747772405083562540854798057728 (-2712612785883709396875230409/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1425336246522768172596175718532594139470699723436538214892956190880523102571083700800655256757811935381995234444108934650673792007728047821091655686637780223520992896246987458648566925554899250094944878512599291430167312084309146245290291116257410 (-271440308228040315884488839/76265050000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 538080947329272475916982889959585562822973241564637965628977412907914368570525567995075750568894091753936253491403206888813669344399169748474815003129489908611232546559555689604362129788881121972218901979924066808313046565117086052180699614404864 (-2703294805007817475349313489/762650500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2542035083236138706577071092863414046539469004372670173941868841691293620078024680826306370623950285100040836606117338564121601862361880927794356942807359197424677139414725341877350539832205321063341470164504435380086662964042745598148257931415817 (-1140388685971399319153529/321116000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2199143693299647675467736500743867303634423422314894697257199975291084571507288890470524699593342408317329924946205254638193067618561089008508977025762891520291100969808362536053380356203548792826334508906627691156561342031186614068949378344521858 (-70279330464228772149/20000000000000000000:ℚ) true)))

private theorem localReplay444_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay444_model.capPower j) (localReplay444_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay444_directCaps : Array ℕ := #[1594868754092779588419, 10728547193863467497803, 7966597524850662646062, 1712733457894198410421011, 1073586387015065948113978, 1115862631272444894879441, 83065167307596454658189, 41127520672547322098486, 498858369781704424153852, 934621317651593871963189, 1106030066425035506645, 1625803591093347857525601, 1183906305612698408196, 105833925562106126232003, 586837133320583344083, 958762369457631209486, 1608848079030480425691346, 1569358445604368255294438, 313468549784432637576, 1446989519744759294337308, 440551690393400183028369, 1251531297275604466459950, 87220475975860841200371, 12849945505799791283070, 95982427251450861945874, 393289130383486778157754, 1383133827686317959077344, 15040126413227718232375, 80584522643721340384071, 1303709389808923919924571, 22368551031232414860994, 1639130120384039648599, 1284271656546668915311649, 1015820226104738701766869, 21415436313360166213684, 999051451185970273656818, 24077513278161412468890, 108933068586069897745, 112627606251150882087289, 126515626813056879425699, 1446538191182515932650, 1033323917951095827954, 723775755284458054022105, 49523834077722010962110, 139194088332670012220518, 182600483307510571305563, 1767909885201451371401219, 828302062273845325075120, 63424518604947833876888, 1481143071325695444975708, 1347413760872546557256355, 732962648084719749314752, 12895463241543939658177, 115728190819103601222318, 355029765876190662731167, 85195243233269886327271]

private def localReplay444_directCoeff (j : Fin 56) (i : Fin 3) : ℤ :=
  let code := localReplay444_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay444_directUpper (j : Fin 56) (i : Fin 3) : ℕ :=
  (localReplay444_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay444_directValid (j : Fin 56) : Prop :=
  (∀ i : Fin 3, (localReplay444_directCoeff j i).natAbs≤100000000 ∧
    (localReplay444_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay444_directUpper j i)^21) ∧
  localReplay444_directUpper j 0 + localReplay444_directUpper j 1 + localReplay444_directUpper j 2≤100000000

private def localReplay444_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤56) (j : Fin n) :
    Fin 56 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay444_supportThrough32 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough56 : ∀ j : Fin 24,localReplay444_directValid (localReplay444_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay444_support_checked : ∀ j,localReplay444_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay444_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay444_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h56 : j.val<56
  · let offset : Fin 24 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay444_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay444_supportThrough56 offset
    rwa [atIndex] at valid
  omega

private def localReplay444_packedTree0 : ScopedClippedTree 56 11 :=
  .split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 942636024939594246492724769790654400821317857841314138678462846643641157713621554129988153430604207930643756398347537651793581125828022063268793602961831814920418107102704020817076264977779270838048604238956281227427783309161504877016662491922688 (-1775877920348241240609/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 877242781349410513138194713637396763034592822560994467513787696969324052702947633521773074573906965341333290536654969346111236764354632779054209429182346159953788052738870511788191827146329559741657193803436923903263141113451887138086447678976130 (-2712449297324337667911994281/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 706735140567827830886500420833477598371721123408954242269686205375070856805731726347676866680812996824513226639503372419489713533361447715579799662294638037693465413501163556104150177575492936570839870071784863336640699223245595662032548869726338 (-175991330968547547747/50000000000000000000:ℚ) true))

private theorem localReplay444_packedTree0OK : localReplay444_packedTree0.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay444_packedTree1 : ScopedClippedTree 56 11 :=
  .split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 729452440614296708195850123388555730332208805825866307290723623015364396203759290794611458169652886848060010427877807076314839639465111200776229384874074858336749838985122592100956975392193280553616336483497728616797734731266490495591033737183488 (-2707281584485375565197960333/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1392005473112870413918844847309156988364311705486511019117845838718396462682195583379582164505313360241125805032066094650322400196871797979559770683919743473672739746361566529124657491449092051121644703693148052843829416734063901618157499931074690 (-27089533085480135359712823/7626505000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 668568337596621676937562718116282535349728032109422151271104470214068023931391492112887885739279990368742889162145844176650737612770283310640689510706929845021460916485144361012183824618030363312506617192498005947264747772405083562540854798057728 (-2712612785883709396875230409/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1425336246522768172596175718532594139470699723436538214892956190880523102571083700800655256757811935381995234444108934650673792007728047821091655686637780223520992896246987458648566925554899250094944878512599291430167312084309146245290291116257410 (-271440308228040315884488839/76265050000000000000000000:ℚ) true)))

private theorem localReplay444_packedTree1OK : localReplay444_packedTree1.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def localReplay444_packedTree2 : ScopedClippedTree 56 11 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 538080947329272475916982889959585562822973241564637965628977412907914368570525567995075750568894091753936253491403206888813669344399169748474815003129489908611232546559555689604362129788881121972218901979924066808313046565117086052180699614404864 (-2703294805007817475349313489/762650500000000000000000000:ℚ) true)

private theorem localReplay444_packedTree2OK : localReplay444_packedTree2.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def localReplay444_packedTree3 : ScopedClippedTree 56 11 :=
  .split 1 true localReplay444_packedTree1 localReplay444_packedTree2

private theorem localReplay444_packedTree3OK : localReplay444_packedTree3.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree1OK,localReplay444_packedTree2OK⟩

private def localReplay444_packedTree4 : ScopedClippedTree 56 11 :=
  .split 2 false localReplay444_packedTree0 localReplay444_packedTree3

private theorem localReplay444_packedTree4OK : localReplay444_packedTree4.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree0OK,localReplay444_packedTree3OK⟩

private def localReplay444_packedTree5 : ScopedClippedTree 56 11 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2542035083236138706577071092863414046539469004372670173941868841691293620078024680826306370623950285100040836606117338564121601862361880927794356942807359197424677139414725341877350539832205321063341470164504435380086662964042745598148257931415817 (-1140388685971399319153529/321116000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2199143693299647675467736500743867303634423422314894697257199975291084571507288890470524699593342408317329924946205254638193067618561089008508977025762891520291100969808362536053380356203548792826334508906627691156561342031186614068949378344521858 (-70279330464228772149/20000000000000000000:ℚ) true))

private theorem localReplay444_packedTree5OK : localReplay444_packedTree5.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay444_packedTree6 : ScopedClippedTree 56 11 :=
  .split 0 false localReplay444_packedTree4 localReplay444_packedTree5

private theorem localReplay444_packedTree6OK : localReplay444_packedTree6.check localReplay444_model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree4OK,localReplay444_packedTree5OK⟩

private theorem localReplay444_tree_checked : localReplay444_tree.check localReplay444_model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  rw [show localReplay444_tree=localReplay444_packedTree6 from rfl]
  exact localReplay444_packedTree6OK

private theorem localReplay444_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay444_tree : ScopedClippedTree ns nc)
    (banks : localReplay444_tree.BanksSound M p X R) (checking : localReplay444_tree.check M R=true) : False := by
  induction localReplay444_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay444_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay444_model.core.parameters p X localReplay444_model.core.orders localReplay444_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay444_model.core.signs i (localReplay444_model.core.orders i 0))
    (bank : localReplay444_tree.BanksSound localReplay444_model p X ((tailRatioRanges (1:ℚ)).bisect 1 false false))
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains X localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay444_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay444_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay444_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay444_support_checked j
      have power (i : Fin 3) :
          (localReplay444_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay444_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay444_directCoeff j) (localReplay444_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay444_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay444_scoped_sound_of_rows hCore ranges localReplay444_tree bank localReplay444_tree_checked

theorem exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay444_model.core.parameters.k:ℝ) (localReplay444_model.core.parameters.A:ℝ)
      (localReplay444_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
  have hA : (localReplay444_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay444_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay444_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)+(localReplay444_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay444_model.core.signs i (localReplay444_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay444_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 (pairFloor0 1)
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay445_supportWords : Array ℕ := #[302055911942857032067818800976656931992914758428774979246965560055823023256594340681975289849669884381925670979092328442043069430622709556980498026994541358230006554052681222470175769471069442313380042542355034470163237264571366924367565731377576852834518184360180342085133418721461610013177835415683538383428903854165648127680887842701421500910292751885525415016248870482268937304741525899451656070319440502006501,
  31158320836771454391268138544127551644489769703248714203667033466544331083583792920479390611022567779056354194390225878524220047534047497063462637355818156947910832491755284873026711125789390449550143712869298649002833391399073348447607446695304243775828652709054708399966298416820057572055515536645284150414754699559411814432366609754747928473290795926844639327082520295565972283448875030078388527309496881990826,
  182933784857627781755725742131977868446039257479683541992977776377453357429127]

private def localReplay445_model : ClippedChartReplay 64 35 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay445_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay445_tree : ScopedClippedTree 35 8 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1801936897829015736829851135950370998906476535766462924241070124637365002395815694075375758836441402746914278010763292133120541420093975743165586236029969919607478770506551610687007080270553131117582906135453150690071512251811750776229093548302466 (-1779277278969375492623/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2961294695486843948182014574860748993852378084243372282715540659298829493854644516830550579198402960555445697141935079123988386787325055921933349041699029697750169640112106461861709031085122980546644269660203593681481620328015350305318489484570883 (-271320283289559181860706747/76265050000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2662230575554857841674133561979651080434819286072385975173810194595187886740406142609568381450415313295625373563338518692935321505663798126741344928527987567909304958727691999477806112065271023725034153235592548153468475588194852144911741531554048 (-67037671400916113007338979/19066262500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2683233518671860739167786467025644666949156696233138439683980939359475707613725436212665751985261317195926857715960005337623399220837969870659449486103782222160786160754818581762456638870840576669624846251447000041921280484857007842094360703140096 (-2705837552838526543784689257/762650500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3013374883604744334651319614397535106512585238033933271618377568380979221506491349784004804763298826899888124362608451975115473644813105196000686816530533194590264255951248239050512216059305609969430378216680447239803858694081285127755582394126595 (-529387193504412123963034773/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1531001979110653724942920002477260615602460527038340492069274771821080161567152680837190157218819930634256534365212681807097819653622992479960714503334573271955503832043293280938787236809823379734870428584992707827423235573157589377838666947576068 (-2708920567136679353882780079/762650500000000000000000000:ℚ) true))))

private theorem localReplay445_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay445_model.capPower j) (localReplay445_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay445_directCaps : Array ℕ := #[506650205012671830545541, 1622049354973901447533662, 12166258410604568377284, 366164411961141687593738, 427551159330648990627690, 733012385809965484309276, 1729874896793138715570917, 690018736746469696997930, 26670497914672680200295, 1721991345688743689319342, 513418520345914118056059, 771333875723659921978334, 35090428949546671969857, 1692982651823269135025662, 722672078916061106279449, 663535600151279213669817, 114428305722737790703, 693551606738169006103551, 42031682564610511037211, 497405161297008339864316, 680929205043459116985514, 1599694441458293608588547, 597681713749688739127910, 12161592780968354817710, 15040126413227718232375, 639895636489293732481432, 707228065394116458984233, 600746997734163438493651, 1708069962748419472552155, 110117876636109286750745, 88742392202516298554112, 1668217231429926274915771, 686604516724243316116318, 571492099803807645972888, 28461437164644841652877]

private def localReplay445_directCoeff (j : Fin 35) (i : Fin 3) : ℤ :=
  let code := localReplay445_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay445_directUpper (j : Fin 35) (i : Fin 3) : ℕ :=
  (localReplay445_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay445_directValid (j : Fin 35) : Prop :=
  (∀ i : Fin 3, (localReplay445_directCoeff j i).natAbs≤100000000 ∧
    (localReplay445_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay445_directUpper j i)^21) ∧
  localReplay445_directUpper j 0 + localReplay445_directUpper j 1 + localReplay445_directUpper j 2≤100000000

private def localReplay445_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤35) (j : Fin n) :
    Fin 35 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay445_supportThrough32 : ∀ j : Fin 32,localReplay445_directValid (localReplay445_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay445_supportThrough35 : ∀ j : Fin 3,localReplay445_directValid (localReplay445_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay445_support_checked : ∀ j,localReplay445_directValid j := by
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
  by_cases h35 : j.val<35
  · let offset : Fin 3 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay445_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay445_supportThrough35 offset
    rwa [atIndex] at valid
  omega

private def localReplay445_packedTree0 : ScopedClippedTree 35 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1801936897829015736829851135950370998906476535766462924241070124637365002395815694075375758836441402746914278010763292133120541420093975743165586236029969919607478770506551610687007080270553131117582906135453150690071512251811750776229093548302466 (-1779277278969375492623/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2961294695486843948182014574860748993852378084243372282715540659298829493854644516830550579198402960555445697141935079123988386787325055921933349041699029697750169640112106461861709031085122980546644269660203593681481620328015350305318489484570883 (-271320283289559181860706747/76265050000000000000000000:ℚ) true))

private theorem localReplay445_packedTree0OK : localReplay445_packedTree0.check localReplay445_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay445_packedTree1 : ScopedClippedTree 35 8 :=
  .split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2662230575554857841674133561979651080434819286072385975173810194595187886740406142609568381450415313295625373563338518692935321505663798126741344928527987567909304958727691999477806112065271023725034153235592548153468475588194852144911741531554048 (-67037671400916113007338979/19066262500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2683233518671860739167786467025644666949156696233138439683980939359475707613725436212665751985261317195926857715960005337623399220837969870659449486103782222160786160754818581762456638870840576669624846251447000041921280484857007842094360703140096 (-2705837552838526543784689257/762650500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3013374883604744334651319614397535106512585238033933271618377568380979221506491349784004804763298826899888124362608451975115473644813105196000686816530533194590264255951248239050512216059305609969430378216680447239803858694081285127755582394126595 (-529387193504412123963034773/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1531001979110653724942920002477260615602460527038340492069274771821080161567152680837190157218819930634256534365212681807097819653622992479960714503334573271955503832043293280938787236809823379734870428584992707827423235573157589377838666947576068 (-2708920567136679353882780079/762650500000000000000000000:ℚ) true)))

private theorem localReplay445_packedTree1OK : localReplay445_packedTree1.check localReplay445_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay445_packedTree2 : ScopedClippedTree 35 8 :=
  .split 1 false localReplay445_packedTree0 localReplay445_packedTree1

private theorem localReplay445_packedTree2OK : localReplay445_packedTree2.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay445_packedTree0OK,localReplay445_packedTree1OK⟩

private theorem localReplay445_tree_checked : localReplay445_tree.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  rw [show localReplay445_tree=localReplay445_packedTree2 from rfl]
  exact localReplay445_packedTree2OK

private theorem localReplay445_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay445_tree : ScopedClippedTree ns nc)
    (banks : localReplay445_tree.BanksSound M p X R) (checking : localReplay445_tree.check M R=true) : False := by
  induction localReplay445_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay445_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay445_model.core.parameters p X localReplay445_model.core.orders localReplay445_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay445_model.core.signs i (localReplay445_model.core.orders i 0))
    (bank : localReplay445_tree.BanksSound localReplay445_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).Contains X localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay445_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay445_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay445_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay445_support_checked j
      have power (i : Fin 3) :
          (localReplay445_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay445_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay445_directCoeff j) (localReplay445_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay445_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay445_scoped_sound_of_rows hCore ranges localReplay445_tree bank localReplay445_tree_checked

theorem exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfiGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay445_model.core.parameters.k:ℝ) (localReplay445_model.core.parameters.A:ℝ)
      (localReplay445_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).Contains (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
  have hA : (localReplay445_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay445_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay445_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)+(localReplay445_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay445_model.core.signs i (localReplay445_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay445_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay446_supportWords : Array ℕ := #[434156611165209381140545918499335923215667297915974365736933849740272547542908878050514482405810153282120784369058208843272700868073639298159109389430989487410685294433309331392142965489801782842533508981056808423761767266887225432315267587166150232282917216053231135179683924172276351954794219600824788070915904142154053034038217466864445998244473070761933724649496680362513462930242805213332017351261824128413215,
  415249924867909349277453678266044776550800210943706244316122194417828228757651857005967629502455465626369727510200692115871076920046015592284525835927742469658167373843080904562575719834523194483109213378656527439082768703438039750149529690247737979552015175194472473615479169758584339748032071032365206039013603745766720595726896843792370518141391077604907707936245598153108205106015818074268768380718178645217165,
  2352596741287297452422790568339676810234782402360164]

private def localReplay446_model : ClippedChartReplay 64 34 11 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay446_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay446_tree : ScopedClippedTree 34 11 :=
  .split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1608245742976222308661780599658819362652873643831391525706291614586277162369706111617003675052392490497214283347025635210888456289788371046679722243201311232779526322058352755798761126322333513019973225775506386500037351110411648231879809366859906 (-2714580815288614570529540181/762650500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 838186736140944757195192921997258743373568029758638192984625826549053825540933529023304428596685855342189959191468674237666435688474940001461519127503657329791987896849551510863839437656209376698489170082236996186392336292518345206257745203339394 (-542894243007987326346686073/152530100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 845193126259361783385082606903930771981535718302302608861411455505171865297531520734085450307740754755285204704559990890425488894128091127193474383250517955796926678124641418533066336854138451358101143689950394836557164883000520273065350610124930 (-541571633613762450130525137/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2053578229349017309078954452903347054648797982912697748645825043987509486941215214753620969713719740857983893930215281824563820015829472989662255596696387480085194925079852083176136169481440857386263416411568808388334994721056438043323749198856448 (-2714298334410096211869643881/762650500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2294784743407914702241425761797728714903280161282397831142910009482658062698266029274512521632553607180150913950933646678535415254948218468769495087275019594107943885560363388219894338937007163437590459974103429790157129556262870839078810160726275 (-1779002758684747280607/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2423783916204025727869230802224190347773205300416990045775707502821326968911664739670968679766529016608493986805923764556910644377699709651406967827935914692557264956906769046113305200470848120904890108759631416039577732141738008660201796717830402 (-35547313446255056900482713/10034875000000000000000000:ℚ) true)))

private theorem localReplay446_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay446_model.capPower j) (localReplay446_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay446_directCaps : Array ℕ := #[222931677269671139100815, 1156787613794474704123565, 3548856443034901489, 1363156917196713459031, 250213493031735580418507, 1138828465395951451178725, 1199550597534685249002, 11078866413420844237, 1251531297275604466459950, 1047074379055274546223731, 335694949835887667811149, 5733226509595121890417, 21916011016523886845914, 8993274204077947173999, 321806551130331473326310, 294680992491514267385635, 3630409242714226842935, 998156279748352149805109, 227428828720904477162098, 76925158366393569693581, 13027184346664150896180, 1347413760872546557256355, 1302133436504363477969600, 373571430465118697732929, 355650598992129389456074, 42971502655883740472081, 34925938380344596586422, 18984853128537171362132, 1243491195779107774, 2390882295965884891829, 773621931728635311758, 341436932587338507842175, 1152979747382850675555884, 24857961133756214366673]

private def localReplay446_directCoeff (j : Fin 34) (i : Fin 3) : ℤ :=
  let code := localReplay446_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay446_directUpper (j : Fin 34) (i : Fin 3) : ℕ :=
  (localReplay446_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay446_directValid (j : Fin 34) : Prop :=
  (∀ i : Fin 3, (localReplay446_directCoeff j i).natAbs≤100000000 ∧
    (localReplay446_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay446_directUpper j i)^21) ∧
  localReplay446_directUpper j 0 + localReplay446_directUpper j 1 + localReplay446_directUpper j 2≤100000000

private def localReplay446_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤34) (j : Fin n) :
    Fin 34 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay446_supportThrough32 : ∀ j : Fin 32,localReplay446_directValid (localReplay446_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay446_supportThrough34 : ∀ j : Fin 2,localReplay446_directValid (localReplay446_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay446_support_checked : ∀ j,localReplay446_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay446_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay446_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h34 : j.val<34
  · let offset : Fin 2 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay446_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay446_supportThrough34 offset
    rwa [atIndex] at valid
  omega

private def localReplay446_packedTree0 : ScopedClippedTree 34 11 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1608245742976222308661780599658819362652873643831391525706291614586277162369706111617003675052392490497214283347025635210888456289788371046679722243201311232779526322058352755798761126322333513019973225775506386500037351110411648231879809366859906 (-2714580815288614570529540181/762650500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 838186736140944757195192921997258743373568029758638192984625826549053825540933529023304428596685855342189959191468674237666435688474940001461519127503657329791987896849551510863839437656209376698489170082236996186392336292518345206257745203339394 (-542894243007987326346686073/152530100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 845193126259361783385082606903930771981535718302302608861411455505171865297531520734085450307740754755285204704559990890425488894128091127193474383250517955796926678124641418533066336854138451358101143689950394836557164883000520273065350610124930 (-541571633613762450130525137/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2053578229349017309078954452903347054648797982912697748645825043987509486941215214753620969713719740857983893930215281824563820015829472989662255596696387480085194925079852083176136169481440857386263416411568808388334994721056438043323749198856448 (-2714298334410096211869643881/762650500000000000000000000:ℚ) true))))

private theorem localReplay446_packedTree0OK : localReplay446_packedTree0.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay446_packedTree1 : ScopedClippedTree 34 11 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2294784743407914702241425761797728714903280161282397831142910009482658062698266029274512521632553607180150913950933646678535415254948218468769495087275019594107943885560363388219894338937007163437590459974103429790157129556262870839078810160726275 (-1779002758684747280607/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2423783916204025727869230802224190347773205300416990045775707502821326968911664739670968679766529016608493986805923764556910644377699709651406967827935914692557264956906769046113305200470848120904890108759631416039577732141738008660201796717830402 (-35547313446255056900482713/10034875000000000000000000:ℚ) true))

private theorem localReplay446_packedTree1OK : localReplay446_packedTree1.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay446_packedTree2 : ScopedClippedTree 34 11 :=
  .split 0 false localReplay446_packedTree0 localReplay446_packedTree1

private theorem localReplay446_packedTree2OK : localReplay446_packedTree2.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree0OK,localReplay446_packedTree1OK⟩

private theorem localReplay446_tree_checked : localReplay446_tree.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false false)=true := by
  rw [show localReplay446_tree=localReplay446_packedTree2 from rfl]
  exact localReplay446_packedTree2OK

private theorem localReplay446_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay446_tree : ScopedClippedTree ns nc)
    (banks : localReplay446_tree.BanksSound M p X R) (checking : localReplay446_tree.check M R=true) : False := by
  induction localReplay446_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay446_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay446_model.core.parameters p X localReplay446_model.core.orders localReplay446_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay446_model.core.signs i (localReplay446_model.core.orders i 0))
    (bank : localReplay446_tree.BanksSound localReplay446_model p X ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false false))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false false).Contains X localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay446_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay446_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay446_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay446_support_checked j
      have power (i : Fin 3) :
          (localReplay446_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay446_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay446_directCoeff j) (localReplay446_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay446_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay446_scoped_sound_of_rows hCore ranges localReplay446_tree bank localReplay446_tree_checked

theorem exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay446_model.core.parameters.k:ℝ) (localReplay446_model.core.parameters.A:ℝ)
      (localReplay446_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false false).Contains (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
  have hA : (localReplay446_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay446_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay446_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)+(localReplay446_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay446_model.core.signs i (localReplay446_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay446_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay447_supportWords : Array ℕ := #[492936795727355011252118491683358677720213829124983482807045770460696036166533368278550352059216739236494619480177123476753419782361012956414558926747361008051938930343894896805500622561388080157305667311692245211871318651877357012289981619010416825495424783845698547162781757034857463793645449032528475970806720173813129113636128786370823545656483527799252629661842170968104355476935072508466810517220975066769835,
  332122626168858730807949131121014554576798600986528652686653803986833206270294221742282000899803768538972720985076891243600802940820228386024631439138413757563404611040314519787818908620033599157651896760462407553330763310557289052900427958872083398280728859525905423760080291956785267784239953849494184234963622347784785422028730892053992840505774692239964286138566827193633570709171765529689341381378544780042969,
  699431126934825386047307707362136764830026214504373930952422419956123032471052947206034675227465140984982536069389381264885080861296764727260459471630320586020755434736335642985066379084994472388509602692528948134612808192981060491680101370568773305370725695455714081449948964412137123215805259851934054535132037839200827079097121039590983185185233551216952198463617393415580380394182580814364636867989027225805972,
  541930790831206410082315495362140471929831361156034017365055827818707682295950667777778410144341209066473707270552607314498239145803362395860820565880856243812216821136613534424176693252643738647947844335189746732912571348721235984973136140955394272432793265857506987852386488538189284894474926259748882240304649980777627955485120702240368442266425666050155799100133593024813439185580685599377632606465513126403436,
  201073453135790066420811004872242596517226844883637957033159698245437281242734278318549573451232106521476662668696682831669224332206491778013371465520566142542952224865451205698176005679395944294829013442713069837527079373582838852828946530278201537485245548687719437560978591184817094]

private def localReplay447_model : ClippedChartReplay 64 75 19 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay447_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(331909199751/1250000000000:ℚ),(156585769641/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(106348920067/250000000000:ℚ),(156585769641/625000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay447_tree : ScopedClippedTree 75 19 :=
  .split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2544692625597749770400735743960007527363947988182820192959826222795804713550718901931807481509675734744847609268711066585053775259264176250607045849476623692094674581159602169423215944708074401824302423561050538363392147119495105419559108276928640 (-2696798760311132794820556051/762650500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2836322326187976458908226326630024501868918597442773655664599374175244116981900190789542302192321717639659838736437816078577518042064841429414174010156329639325818109958220190943708559949708437917833735197674191436598946386951606145537022468538498 (-1774130979133443897663/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2677604099580764340659719888068618415716490216191245800413002112522308992300902455133790202013757950210290577289332712138374916010461325107679208947679763535458822999368303737063195082475791738597809888419059887441019470542620264099840100344979586 (-2709481625110641846735773571/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2826873150657163679819415037112951199637577350539764452771973561634790706799682204749317359764469897460262739338547572914354343160474555781127059355890587105767716998597492526081087762791761947143389412753325290218077419173901789812816642522874112 (-1357038610432741581095120751/381325250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2974317926753680003776725432659295057325796678938860157796962603334792910267747336859872050872112438188686079730661533331571189297109370725523619828217772025197856651452277961020443289506086380264832096792721849535865343414239617143422961457389698 (-81644640451984990524675201/23832828125000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2783075001121939610795894726167788978503131066909040695179913947087724412635716133722942935832797602891501826991554071683318973992536996291684164297287051432046806430322749840388329094896886384609316995114468385529968764762788759792137792555712779 (-108327220131452703474891273/30506020000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2964286055321000295789041025066908740232891093573256820657297440483858433298899180773696726819139895546166697824394216221795038778421477751560928845245257529847742840014626506840716262791897209344041575016754125491766985200553016861069165162529027 (-337423309126206914468356231/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2334666919138910526175777245273648859311787684938104165767480245951501571252999592167060005604054717327252205149733940234890135915199883572476019494538363234722039649053420388277639469874536232166794536266578894230851243819433049913503605177458947 (-42396284446155533942963559/11916414062500000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2940477493037500946430702088708642677774863116805532415309332850394821683765993075451494298268625672222490789420930638269347123369910708119128411685478747002273900948753606859835688558801313250396252150491855841372275019253602759248340615585677442 (-3786332958438129880263207537/1067710700000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2035825109766239732998422038991567791648998601820118000244596454831208304470615496248022211753650752186794337583123837164851107827297017097625228032202613005790029240557890211780364860011703201232001586361279801722469687010480212439207211556213007 (-9478901679170028151200932193/2669276750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2899082980376810306631858612873657532164443335345876685544072702024649228624063897727925951293990290652938279615944970081695793177108978818819623742030070983007031512313368521881262780760800531748470812557943590262171243693495400653629863679545617 (-2702832191373309881484784569/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2113355129407657157922213289168607553875755583190333971892940260181306328750739561542189977375733857966959669935149846677520252552130542763543153714911593145476164569453807690009043724080093246152466775713943461049521534057102285716118045645455633 (-1355550063485462887076434149/381325250000000000000000000:ℚ) true)))))))

private theorem localReplay447_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay447_model.capPower j) (localReplay447_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay447_directCaps : Array ℕ := #[621591938643623024114241, 1247085218168758627898400, 104956429003460550919481, 473555735025883265940403, 1503032223685015433925286, 58828477592485840983318, 687231397398181376385, 661492733342964661615506, 658238467951781367786353, 35251223760556934356332, 238938604946618767998601, 1581600347662235411748162, 391014121004785482147133, 7824158072295221505431, 596900899669278276956724, 164539428546276130197369, 203401367327268584154794, 13358937677540206489341, 1209369931315386597156339, 515954804499508401931828, 320284638480183706187462, 1190309977260135158805526, 571114946632043692292766, 61217862613990157671744, 596150150469291703979247, 1191393507412283048916547, 256516477947507797345041, 18341468541472353595711, 15040126413227718232375, 1481143071325695444975708, 1351456806853609184, 571438791518565985592516, 1612503146858528026757349, 350040469971570911328777, 89086337427088493519378, 582750915664210286020477, 242930653514971684558976, 1366807054488370140398796, 32111801751754899454590, 648118826811963375406602, 10168536498026575203410, 1251531297275604466459950, 114428305722737790703, 100631734173390970291828, 123135840560983722033626, 60470247608997147819928, 561123729556788948416449, 97267162144079357488275, 1297118804281941260181087, 352230959996483694616785, 1318854689319222422912274, 244987031554271851194330, 71573314585923067886025, 107778083337258323953412, 87905224320151383392438, 124770685468974911381024, 592926961054776796475863, 1345028384998181562898171, 78995860202450049790849, 579761732570652685293234, 111061922367168686496059, 64157875619871132573693, 104080279775375811731504, 76751595702997478755914, 88742392202516298554112, 1357559434697154239274481, 173477350731034218856625, 66931978531436168183483, 126261774855471952723546, 587913121929148325739178, 123490974737217121435227, 17838949789608580803017, 124202435794055638674761, 576029491597986606074917, 53684935481345472478750]

private def localReplay447_directCoeff (j : Fin 75) (i : Fin 3) : ℤ :=
  let code := localReplay447_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay447_directUpper (j : Fin 75) (i : Fin 3) : ℕ :=
  (localReplay447_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay447_directValid (j : Fin 75) : Prop :=
  (∀ i : Fin 3, (localReplay447_directCoeff j i).natAbs≤100000000 ∧
    (localReplay447_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay447_directUpper j i)^21) ∧
  localReplay447_directUpper j 0 + localReplay447_directUpper j 1 + localReplay447_directUpper j 2≤100000000

private def localReplay447_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤75) (j : Fin n) :
    Fin 75 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay447_supportThrough32 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough64 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough75 : ∀ j : Fin 11,localReplay447_directValid (localReplay447_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay447_support_checked : ∀ j,localReplay447_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay447_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay447_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay447_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay447_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h75 : j.val<75
  · let offset : Fin 11 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay447_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay447_supportThrough75 offset
    rwa [atIndex] at valid
  omega

private def localReplay447_packedTree0 : ScopedClippedTree 75 19 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2544692625597749770400735743960007527363947988182820192959826222795804713550718901931807481509675734744847609268711066585053775259264176250607045849476623692094674581159602169423215944708074401824302423561050538363392147119495105419559108276928640 (-2696798760311132794820556051/762650500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2836322326187976458908226326630024501868918597442773655664599374175244116981900190789542302192321717639659838736437816078577518042064841429414174010156329639325818109958220190943708559949708437917833735197674191436598946386951606145537022468538498 (-1774130979133443897663/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2677604099580764340659719888068618415716490216191245800413002112522308992300902455133790202013757950210290577289332712138374916010461325107679208947679763535458822999368303737063195082475791738597809888419059887441019470542620264099840100344979586 (-2709481625110641846735773571/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2826873150657163679819415037112951199637577350539764452771973561634790706799682204749317359764469897460262739338547572914354343160474555781127059355890587105767716998597492526081087762791761947143389412753325290218077419173901789812816642522874112 (-1357038610432741581095120751/381325250000000000000000000:ℚ) true))))

private theorem localReplay447_packedTree0OK : localReplay447_packedTree0.check localReplay447_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree1 : ScopedClippedTree 75 19 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2974317926753680003776725432659295057325796678938860157796962603334792910267747336859872050872112438188686079730661533331571189297109370725523619828217772025197856651452277961020443289506086380264832096792721849535865343414239617143422961457389698 (-81644640451984990524675201/23832828125000000000000000:ℚ) true)

private theorem localReplay447_packedTree1OK : localReplay447_packedTree1.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def localReplay447_packedTree2 : ScopedClippedTree 75 19 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2783075001121939610795894726167788978503131066909040695179913947087724412635716133722942935832797602891501826991554071683318973992536996291684164297287051432046806430322749840388329094896886384609316995114468385529968764762788759792137792555712779 (-108327220131452703474891273/30506020000000000000000000:ℚ) true)

private theorem localReplay447_packedTree2OK : localReplay447_packedTree2.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay447_packedTree3 : ScopedClippedTree 75 19 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2964286055321000295789041025066908740232891093573256820657297440483858433298899180773696726819139895546166697824394216221795038778421477751560928845245257529847742840014626506840716262791897209344041575016754125491766985200553016861069165162529027 (-337423309126206914468356231/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2334666919138910526175777245273648859311787684938104165767480245951501571252999592167060005604054717327252205149733940234890135915199883572476019494538363234722039649053420388277639469874536232166794536266578894230851243819433049913503605177458947 (-42396284446155533942963559/11916414062500000000000000:ℚ) true))

private theorem localReplay447_packedTree3OK : localReplay447_packedTree3.check localReplay447_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree4 : ScopedClippedTree 75 19 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2940477493037500946430702088708642677774863116805532415309332850394821683765993075451494298268625672222490789420930638269347123369910708119128411685478747002273900948753606859835688558801313250396252150491855841372275019253602759248340615585677442 (-3786332958438129880263207537/1067710700000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2035825109766239732998422038991567791648998601820118000244596454831208304470615496248022211753650752186794337583123837164851107827297017097625228032202613005790029240557890211780364860011703201232001586361279801722469687010480212439207211556213007 (-9478901679170028151200932193/2669276750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2899082980376810306631858612873657532164443335345876685544072702024649228624063897727925951293990290652938279615944970081695793177108978818819623742030070983007031512313368521881262780760800531748470812557943590262171243693495400653629863679545617 (-2702832191373309881484784569/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2113355129407657157922213289168607553875755583190333971892940260181306328750739561542189977375733857966959669935149846677520252552130542763543153714911593145476164569453807690009043724080093246152466775713943461049521534057102285716118045645455633 (-1355550063485462887076434149/381325250000000000000000000:ℚ) true)))

private theorem localReplay447_packedTree4OK : localReplay447_packedTree4.check localReplay447_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay447_packedTree5 : ScopedClippedTree 75 19 :=
  .split 0 false localReplay447_packedTree3 localReplay447_packedTree4

private theorem localReplay447_packedTree5OK : localReplay447_packedTree5.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree3OK,localReplay447_packedTree4OK⟩

private def localReplay447_packedTree6 : ScopedClippedTree 75 19 :=
  .split 2 true localReplay447_packedTree2 localReplay447_packedTree5

private theorem localReplay447_packedTree6OK : localReplay447_packedTree6.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree2OK,localReplay447_packedTree5OK⟩

private def localReplay447_packedTree7 : ScopedClippedTree 75 19 :=
  .split 1 true localReplay447_packedTree1 localReplay447_packedTree6

private theorem localReplay447_packedTree7OK : localReplay447_packedTree7.check localReplay447_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree1OK,localReplay447_packedTree6OK⟩

private def localReplay447_packedTree8 : ScopedClippedTree 75 19 :=
  .split 0 false localReplay447_packedTree0 localReplay447_packedTree7

private theorem localReplay447_packedTree8OK : localReplay447_packedTree8.check localReplay447_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree0OK,localReplay447_packedTree7OK⟩

private theorem localReplay447_tree_checked : localReplay447_tree.check localReplay447_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false)=true := by
  rw [show localReplay447_tree=localReplay447_packedTree8 from rfl]
  exact localReplay447_packedTree8OK

private theorem localReplay447_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay447_tree : ScopedClippedTree ns nc)
    (banks : localReplay447_tree.BanksSound M p X R) (checking : localReplay447_tree.check M R=true) : False := by
  induction localReplay447_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay447_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay447_model.core.parameters p X localReplay447_model.core.orders localReplay447_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay447_model.core.signs i (localReplay447_model.core.orders i 0))
    (bank : localReplay447_tree.BanksSound localReplay447_model p X (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false))
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).Contains X localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay447_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay447_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay447_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay447_support_checked j
      have power (i : Fin 3) :
          (localReplay447_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay447_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay447_directCoeff j) (localReplay447_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay447_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay447_scoped_sound_of_rows hCore ranges localReplay447_tree bank localReplay447_tree_checked

theorem exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfiGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay447_model.core.parameters.k:ℝ) (localReplay447_model.core.parameters.A:ℝ)
      (localReplay447_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false).Contains (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
  have hA : (localReplay447_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay447_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay447_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)+(localReplay447_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay447_model.core.signs i (localReplay447_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay447_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay448_supportWords : Array ℕ := #[639039421286231300754373061601479927811901276842861754959447063873354344065397491926915343960407736773571532533070507666729678960636056368352695558199935563174617008294252430498682739234347010055101606209596329514064583479483756276496868141320379993522103397920604570442402105077526941921419606873041307492941367102064751893331123263791951411458099072336832085731119514718479510488253762306422224658135291124965003,
  832251375896501086931739034369187589853011036668482137018539100494265147317270746776754923927513856309658834471600438616257038571268162879331893644774606779451439902119788452946513270314893348763556281872220998701555325178549790124439354115822681607711517776798468315089564146951421829855283780378503363841201400141689985973811945284258657340086909951572953524297518345077130867267572362542936483914289664947938339,
  134331623455044158759604713466300665245502884640449479430237985423542123443179525687955782549941425986331294625711273506799036235526609897710181205723298675281207782645196516832302567156962345878757114742345556772533086981589094088812690578419137711968299640282834165655655367250916217188344588215919785105206551808795605514957016009661150825511667802979645754226798230458207133518283794553629308731021477468702992,
  356294938108508833621441259007436263245107059501861691945518138735108477767605028697983418023246052020102581513442117185555251389763057812655277078905968428695681294719468069005819177344512808921940624445728045993149021787826615757037247467537222123022733208230584948479826615739984475581933920093565458109785992701744111859474159918691195243337500927724391691930783761763614746086698630200980376471066981818056763,
  717455526595220747715225200310003709240106773938629444944953532688405050773928937543782133423814072384431319503236224393196399114358782892435073126560655654278614190363486905215677912698400165232235972754527455935160952064371653682434187476314833430323176289701719050341077574481291908558067117444395969773104997505587554116098655757545059265507155179517769368795290620051409388658312910677093395608030921501333258,
  182724702708935982836572515179990003477304697730951997308706541431202431126907480207180519014513457872108776109203504197596621658201707721581139280460802419817057653027706359675743259474770239019629867679805249384673827722913644568692575756577784110725962836943627357955746837965476771458648809319308685756646583736933156004651936405245242313950026436035638245234216981870982105423763775044884295763228075250687914,
  124317050091405547815317401314044477677342803377644525275244670931708392946107400846485709134609615485066678287378810514052123498223904081405734731424855266728395214374707097794492276747446485406026329431575249699125523501432507533231147282819257103212794144796384005540722060012065794422425170923514717854107867435315179895950718126719137442329721401907144135616]

private def localReplay448_model : ClippedChartReplay 64 110 24 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay448_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(1330348412171/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(46340944961/75000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1281239169343/2000000000000:ℚ),(193546310659/300000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3857906444151/5000000000000:ℚ),(147043363537/312500000000:ℚ),(242245572411/1625000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1883808104229/2500000000000:ℚ),(309199466473/625000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5916325140767/10000000000000:ℚ),(344397479769/625000000000:ℚ),(36256551147/125000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay448_tree : ScopedClippedTree 110 24 :=
  .split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2768260287961826465418891315924031340120931021407659478605334142989393929043705756755199037479433001736615354902104681380098662584413664764557199669044990361317044483966728528758476999255345436438791218954137531102109191976595188087053169096843392 (-539676570418867623352537119/152530100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1433939443769340183220967275078466658603336451731816391522739286356117280617418263645233780064252162477947226538764701508432815232588611644040440518507136125004182378656333904515126571673829289565342435966821826525928257896404467010272073171263618 (-542711291614699580429239293/152530100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2900613237595293856000515796875284727101262161217168713656761928894254499971101400261066308254200106305545142412773521753232052288813273871963994969144973973952751127274737603506325937622161511222995023275075677343082933479451565574872044597620866 (-886634414684236316079/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2003810097094924059305508119954788383886439226709478410404910657679626242869623564979397095396568378019978197230664349620907195206416934585921075326060075023768457334740909199474570960621583505223917300347595159145361085953470946703665325680849152 (-2714150554194961731267853161/762650500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2491883045260458550241705062352187271185335899535815496635499371662127573921972898845690199765053139864411822214479830736593979075392262200468606753003695972341003209952332160161937926342435154547571490328655090449481020588781270249990364022571264 (-677175978251015534635679049/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1101208623153468993963717369667224674595430244365832982276045441685651338050861883407348493130211835837772919800497425721818051432515704887352323922767859378412215436855267753563321469710044730877951694612265415132348473651871302104878271317831936 (-16947664357854887090627061/4766565625000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3044108022595201461340963905335758540108406192021838097907245270477849676964628978778272000441511805779305841378145107079818164635938217593471704682810439886046784771575854632246701966889868055212555690505719505101031469292259634974627888891474048 (-2673931812524837046505968429/762650500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2918123495589899017988924168413140147489260869596091161777103284249931431438004825674790849974011557628551841701367026372259123408852352283382587384774944955694255207327748624057257710631308357902386145781931758026672025836961507593790950605213824 (-67433323740470552797/20000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1601762583615334981852758621509756499077286490128031672712884561680353680000522619532904586101180012365492060992306540607244495296114214675850478436566646687825163317640640060824873954222508677571651890956932230248647558507104826775896373726933260 (-1354584214462760643469620427/381325250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046240589054879156973877913746753016875023237745688754606615341632347558703839999104056451623248800569529958425649627701723930392177166738262385798911451244990690981367466029692382034170436351972972070816401078808816230574923508278677814133198976 (-3746127030457218832562379537/1067710700000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2927626822691047245923748918525663147580225535711787320147053110021341503717276220139082919750448224571790437488805748764115871141669310152198914870551062865594231689232348498965110859631702215405537275418356913986391951913647114003228024428040322 (-73761285217027842963/21875000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1526997784349846456918271310342757303388992704756839610696913862836030453026216073784616880427423757223927660334357227479797001871849127994858533690820716072979291162693869504483022853488221419597874797467283779646334343449372340483226154466029839 (-1352946658662867139616599479/381325250000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2180060721588412670823882016385818790869587324226762498495500388075997786697359420184706714487640674262344474123119676615503442071309390087550813942936277108145877074495272158888068672536865456991362290144537584746837665001567317936746697684054144 (-54275201423567847716470867/15253010000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2831152869858091702861292936817497562512190600486596775362439542866293236825851014616862597394855929295432829513137552886193286925501643309641826485643802121560535935534841286445236333187798766824730094244646648747110400889312934155311618590638353 (-815207253487975235857/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2304683254551936338439190382073003755405184008118721439961079388212049753938008664065875762767720442853763183313767227951052222738177250890055185587896190470340511628153968347631726051669351801485630939144698054461211604864202875506840412695769217 (-176916030047325027117/50000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2930756648012411095082119823731957673495113266182137542633647012398386342384401766134440292174512727978836779278428648068339157399034857693206755049956661336654215333215628600134323702942945596998614012450543622866350391324501065339694015313162369 (-2059491552897681819058821/610120400000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2310986950555625780352723025240553917530459576263127385993690584515742235329442022861837080304846112543752243658561905466611129485834440105883929616507655779849785305092807342586201319913528257904407400490142189330131633356769432718241865470599441 (-17787811912759433823/5000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3039964164188342610360454294690159602351355161343348255800724573422355852523944118579421817415413034215096391933668308514773071832180607843027077707830957192066964740996500314118745200002881115700613006549240946258082590781162062240240810425901186 (-53405837180207673193183263/15253010000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2934876543242401718344307897760977280357587867908399233876834390115267791865535675602607184262919529312073657357452481753809819709450718924021255363797083537487504361404630652955052606716673742122920700891897241689876925342397174946090731911442562 (-105634203592173516167/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1680834842063670225420725268909249826212239311614234335314464464173571090201303830779848285140544697567150703389131129581411190227717273938453631559523690134557144119055196454072050538397483428574760509372694904830300962359668106176215536503898380 (-270390755684701563274654283/76265050000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2921565649665421760954634500148566728873467452800228777086715886019391719399173336340794310880163612245981425767594129839535458965625915418654902031614227848827329963858940172487782523837167735303440556837995111072391160779136098945727294700679298 (-210310215921282713/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1483661446907961910296708795317114697041019384826379569987376427662527585087081740962303280485566513727411823116309008106131673245888503729959846586715310899060574168287414515857359163532520569280846807091591758128160934989133740157831024685633794 (-1349493327577788127497698097/381325250000000000000000000:ℚ) true))))))

private theorem localReplay448_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay448_model.capPower j) (localReplay448_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay448_directCaps : Array ℕ := #[520286816452421983040694, 625496938482020505845044, 396845635097564194791028, 1146794036457399929776172, 567443966007405138311, 10466520777445619839, 1884686255061821544657, 527856791073055244012171, 459345746356601098642404, 1112640394486293614359839, 13007278436174405441151, 208884032249036100600730, 69226508116678610580051, 1100726932061078881598607, 577566353454298405407072, 15642244523756574071524, 518462102796247700951491, 1036533110083330832909953, 266475432554521701288632, 35784828100753518125481, 3617707484916454198635, 14053734856754041712300, 419401716782905644978422, 993691050567042065298369, 21169532165549764957, 995293089400832565619872, 562412424195006716668702, 986888886513115359849245, 545569520693137654865117, 502958370322409876637883, 14483918679823792805258, 389942696555412250660692, 1259243316241407405568269, 1286255944116347207810, 38669787663406463131, 2240361057376046416744, 515284363480662643959631, 10455503312580718928027, 1205878397841523162549347, 488740831068860748283629, 496868550020759238071415, 1372667761590410651788, 1199741991965456714515903, 1174397300682795115590232, 1356529704046438672053, 76381554899540776608871, 38430405415050367292547, 1251531297275604466459950, 512439656260087802525392, 12270375730688805896665, 52857183272613735561401, 16639011190770626638094, 1313515869152617410603674, 1347413760872546557256355, 19017181853161913221621, 491975749277691765984830, 1195253938376255357396938, 21912131560303309782220, 500460585637027946731298, 1200013630250920487902503, 51143518886214500773329, 125714238617177725234511, 479124171491397438015, 500692376928810768100219, 72064603300860301928041, 521600500403925441520015, 1250110087519153285303438, 16477328441592414215, 57961437705864685433995, 1250375780878972971577671, 436249959883124710696, 447193951434248754842632, 544124046269758679828957, 133360892353388278548271, 365619747808508596667196, 485529333618013736960252, 291005748266152468951579, 508371789073575053925804, 109996820248204106482084, 129177398896861869688303, 171452183089437082697559, 261302068243847477184844, 1091343392938841036677383, 508946159886622278465254, 392502859239726265254464, 324577011428463000192057, 346974412485657620523904, 370352043507351472182994, 15040126413227718232375, 1351456806853609184, 1243491195779107774, 1166438917466851201491606, 12501010875325943418099, 9552855775933750143257, 409781993659039699201183, 1069837857981619486778531, 1116307061648818959231650, 36939173398364274483496, 424878924807086164286790, 64667808216147279781640, 15464406969927803805933, 41385352964218869011511, 360135464240346176942309, 624696827369524495802196, 441161455471224182473451, 1136877181916063388467634, 1140803779602130958794530, 203368013779308562436827, 260277723480984365136646, 181583913550421011687570]

private def localReplay448_directCoeff (j : Fin 110) (i : Fin 3) : ℤ :=
  let code := localReplay448_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay448_directUpper (j : Fin 110) (i : Fin 3) : ℕ :=
  (localReplay448_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay448_directValid (j : Fin 110) : Prop :=
  (∀ i : Fin 3, (localReplay448_directCoeff j i).natAbs≤100000000 ∧
    (localReplay448_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay448_directUpper j i)^21) ∧
  localReplay448_directUpper j 0 + localReplay448_directUpper j 1 + localReplay448_directUpper j 2≤100000000

private def localReplay448_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤110) (j : Fin n) :
    Fin 110 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay448_supportThrough32 : ∀ j : Fin 32,localReplay448_directValid (localReplay448_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay448_supportThrough64 : ∀ j : Fin 32,localReplay448_directValid (localReplay448_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay448_supportThrough96 : ∀ j : Fin 32,localReplay448_directValid (localReplay448_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay448_supportThrough110 : ∀ j : Fin 14,localReplay448_directValid (localReplay448_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay448_support_checked : ∀ j,localReplay448_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay448_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay448_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay448_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay448_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay448_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay448_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h110 : j.val<110
  · let offset : Fin 14 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay448_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay448_supportThrough110 offset
    rwa [atIndex] at valid
  omega

private def localReplay448_packedTree0 : ScopedClippedTree 110 24 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2768260287961826465418891315924031340120931021407659478605334142989393929043705756755199037479433001736615354902104681380098662584413664764557199669044990361317044483966728528758476999255345436438791218954137531102109191976595188087053169096843392 (-539676570418867623352537119/152530100000000000000000000:ℚ) true)

private theorem localReplay448_packedTree0OK : localReplay448_packedTree0.check localReplay448_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def localReplay448_packedTree1 : ScopedClippedTree 110 24 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1433939443769340183220967275078466658603336451731816391522739286356117280617418263645233780064252162477947226538764701508432815232588611644040440518507136125004182378656333904515126571673829289565342435966821826525928257896404467010272073171263618 (-542711291614699580429239293/152530100000000000000000000:ℚ) true)

private theorem localReplay448_packedTree1OK : localReplay448_packedTree1.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay448_packedTree2 : ScopedClippedTree 110 24 :=
  .split 2 true
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2900613237595293856000515796875284727101262161217168713656761928894254499971101400261066308254200106305545142412773521753232052288813273871963994969144973973952751127274737603506325937622161511222995023275075677343082933479451565574872044597620866 (-886634414684236316079/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2003810097094924059305508119954788383886439226709478410404910657679626242869623564979397095396568378019978197230664349620907195206416934585921075326060075023768457334740909199474570960621583505223917300347595159145361085953470946703665325680849152 (-2714150554194961731267853161/762650500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2491883045260458550241705062352187271185335899535815496635499371662127573921972898845690199765053139864411822214479830736593979075392262200468606753003695972341003209952332160161937926342435154547571490328655090449481020588781270249990364022571264 (-677175978251015534635679049/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1101208623153468993963717369667224674595430244365832982276045441685651338050861883407348493130211835837772919800497425721818051432515704887352323922767859378412215436855267753563321469710044730877951694612265415132348473651871302104878271317831936 (-16947664357854887090627061/4766565625000000000000000:ℚ) true)))

private theorem localReplay448_packedTree2OK : localReplay448_packedTree2.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay448_packedTree3 : ScopedClippedTree 110 24 :=
  .split 2 true localReplay448_packedTree1 localReplay448_packedTree2

private theorem localReplay448_packedTree3OK : localReplay448_packedTree3.check localReplay448_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree1OK,localReplay448_packedTree2OK⟩

private def localReplay448_packedTree4 : ScopedClippedTree 110 24 :=
  .split 1 true localReplay448_packedTree0 localReplay448_packedTree3

private theorem localReplay448_packedTree4OK : localReplay448_packedTree4.check localReplay448_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree0OK,localReplay448_packedTree3OK⟩

private def localReplay448_packedTree5 : ScopedClippedTree 110 24 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3044108022595201461340963905335758540108406192021838097907245270477849676964628978778272000441511805779305841378145107079818164635938217593471704682810439886046784771575854632246701966889868055212555690505719505101031469292259634974627888891474048 (-2673931812524837046505968429/762650500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2918123495589899017988924168413140147489260869596091161777103284249931431438004825674790849974011557628551841701367026372259123408852352283382587384774944955694255207327748624057257710631308357902386145781931758026672025836961507593790950605213824 (-67433323740470552797/20000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1601762583615334981852758621509756499077286490128031672712884561680353680000522619532904586101180012365492060992306540607244495296114214675850478436566646687825163317640640060824873954222508677571651890956932230248647558507104826775896373726933260 (-1354584214462760643469620427/381325250000000000000000000:ℚ) true)))

private theorem localReplay448_packedTree5OK : localReplay448_packedTree5.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay448_packedTree6 : ScopedClippedTree 110 24 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046240589054879156973877913746753016875023237745688754606615341632347558703839999104056451623248800569529958425649627701723930392177166738262385798911451244990690981367466029692382034170436351972972070816401078808816230574923508278677814133198976 (-3746127030457218832562379537/1067710700000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2927626822691047245923748918525663147580225535711787320147053110021341503717276220139082919750448224571790437488805748764115871141669310152198914870551062865594231689232348498965110859631702215405537275418356913986391951913647114003228024428040322 (-73761285217027842963/21875000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1526997784349846456918271310342757303388992704756839610696913862836030453026216073784616880427423757223927660334357227479797001871849127994858533690820716072979291162693869504483022853488221419597874797467283779646334343449372340483226154466029839 (-1352946658662867139616599479/381325250000000000000000000:ℚ) true)))

private theorem localReplay448_packedTree6OK : localReplay448_packedTree6.check localReplay448_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay448_packedTree7 : ScopedClippedTree 110 24 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2180060721588412670823882016385818790869587324226762498495500388075997786697359420184706714487640674262344474123119676615503442071309390087550813942936277108145877074495272158888068672536865456991362290144537584746837665001567317936746697684054144 (-54275201423567847716470867/15253010000000000000000000:ℚ) true)

private theorem localReplay448_packedTree7OK : localReplay448_packedTree7.check localReplay448_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def localReplay448_packedTree8 : ScopedClippedTree 110 24 :=
  .split 2 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2831152869858091702861292936817497562512190600486596775362439542866293236825851014616862597394855929295432829513137552886193286925501643309641826485643802121560535935534841286445236333187798766824730094244646648747110400889312934155311618590638353 (-815207253487975235857/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2304683254551936338439190382073003755405184008118721439961079388212049753938008664065875762767720442853763183313767227951052222738177250890055185587896190470340511628153968347631726051669351801485630939144698054461211604864202875506840412695769217 (-176916030047325027117/50000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2930756648012411095082119823731957673495113266182137542633647012398386342384401766134440292174512727978836779278428648068339157399034857693206755049956661336654215333215628600134323702942945596998614012450543622866350391324501065339694015313162369 (-2059491552897681819058821/610120400000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2310986950555625780352723025240553917530459576263127385993690584515742235329442022861837080304846112543752243658561905466611129485834440105883929616507655779849785305092807342586201319913528257904407400490142189330131633356769432718241865470599441 (-17787811912759433823/5000000000000000000:ℚ) true)))

private theorem localReplay448_packedTree8OK : localReplay448_packedTree8.check localReplay448_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def localReplay448_packedTree9 : ScopedClippedTree 110 24 :=
  .split 0 true localReplay448_packedTree7 localReplay448_packedTree8

private theorem localReplay448_packedTree9OK : localReplay448_packedTree9.check localReplay448_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree7OK,localReplay448_packedTree8OK⟩

private def localReplay448_packedTree10 : ScopedClippedTree 110 24 :=
  .split 0 false localReplay448_packedTree6 localReplay448_packedTree9

private theorem localReplay448_packedTree10OK : localReplay448_packedTree10.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree6OK,localReplay448_packedTree9OK⟩

private def localReplay448_packedTree11 : ScopedClippedTree 110 24 :=
  .split 0 false localReplay448_packedTree5 localReplay448_packedTree10

private theorem localReplay448_packedTree11OK : localReplay448_packedTree11.check localReplay448_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree5OK,localReplay448_packedTree10OK⟩

private def localReplay448_packedTree12 : ScopedClippedTree 110 24 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3039964164188342610360454294690159602351355161343348255800724573422355852523944118579421817415413034215096391933668308514773071832180607843027077707830957192066964740996500314118745200002881115700613006549240946258082590781162062240240810425901186 (-53405837180207673193183263/15253010000000000000000000:ℚ) true)

private theorem localReplay448_packedTree12OK : localReplay448_packedTree12.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay448_packedTree13 : ScopedClippedTree 110 24 :=
  .split 0 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2934876543242401718344307897760977280357587867908399233876834390115267791865535675602607184262919529312073657357452481753809819709450718924021255363797083537487504361404630652955052606716673742122920700891897241689876925342397174946090731911442562 (-105634203592173516167/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1680834842063670225420725268909249826212239311614234335314464464173571090201303830779848285140544697567150703389131129581411190227717273938453631559523690134557144119055196454072050538397483428574760509372694904830300962359668106176215536503898380 (-270390755684701563274654283/76265050000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2921565649665421760954634500148566728873467452800228777086715886019391719399173336340794310880163612245981425767594129839535458965625915418654902031614227848827329963858940172487782523837167735303440556837995111072391160779136098945727294700679298 (-210310215921282713/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1483661446907961910296708795317114697041019384826379569987376427662527585087081740962303280485566513727411823116309008106131673245888503729959846586715310899060574168287414515857359163532520569280846807091591758128160934989133740157831024685633794 (-1349493327577788127497698097/381325250000000000000000000:ℚ) true)))

private theorem localReplay448_packedTree13OK : localReplay448_packedTree13.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay448_packedTree14 : ScopedClippedTree 110 24 :=
  .split 2 true localReplay448_packedTree12 localReplay448_packedTree13

private theorem localReplay448_packedTree14OK : localReplay448_packedTree14.check localReplay448_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree12OK,localReplay448_packedTree13OK⟩

private def localReplay448_packedTree15 : ScopedClippedTree 110 24 :=
  .split 2 false localReplay448_packedTree11 localReplay448_packedTree14

private theorem localReplay448_packedTree15OK : localReplay448_packedTree15.check localReplay448_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree11OK,localReplay448_packedTree14OK⟩

private def localReplay448_packedTree16 : ScopedClippedTree 110 24 :=
  .split 0 false localReplay448_packedTree4 localReplay448_packedTree15

private theorem localReplay448_packedTree16OK : localReplay448_packedTree16.check localReplay448_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree4OK,localReplay448_packedTree15OK⟩

private theorem localReplay448_tree_checked : localReplay448_tree.check localReplay448_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true)=true := by
  rw [show localReplay448_tree=localReplay448_packedTree16 from rfl]
  exact localReplay448_packedTree16OK

private theorem localReplay448_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay448_tree : ScopedClippedTree ns nc)
    (banks : localReplay448_tree.BanksSound M p X R) (checking : localReplay448_tree.check M R=true) : False := by
  induction localReplay448_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay448_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfjGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay448_model.core.parameters p X localReplay448_model.core.orders localReplay448_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay448_model.core.signs i (localReplay448_model.core.orders i 0))
    (bank : localReplay448_tree.BanksSound localReplay448_model p X (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true))
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).Contains X localReplay448_model.core.orders localReplay448_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay448_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay448_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay448_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay448_support_checked j
      have power (i : Fin 3) :
          (localReplay448_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay448_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay448_directCoeff j) (localReplay448_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay448_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay448_scoped_sound_of_rows hCore ranges localReplay448_tree bank localReplay448_tree_checked

theorem exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfjGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay448_model.core.parameters.k:ℝ) (localReplay448_model.core.parameters.A:ℝ)
      (localReplay448_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay448_model.core.orders localReplay448_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).Contains (pairOrbitRow P) localReplay448_model.core.orders localReplay448_model.core.signs) : False := by
  have hA : (localReplay448_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay448_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay448_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay448_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay448_model.core.parameters.firstTail:ℝ)+(localReplay448_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay448_model.core.signs i (localReplay448_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay448_numeric300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfjGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · exact fun _ j => Fin.elim0 j
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · constructor
            · exact fun _ j => Fin.elim0 j
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · constructor
            · constructor
              · exact fun _ j => Fin.elim0 j
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
              · exact fun _ j => Fin.elim0 j
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · exact fun _ j => Fin.elim0 j
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]])
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 1 false with region | region
  · exact exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 1 false true).covers_bisection region 2 false with region | region
    · exact exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfiGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).covers_bisection region 1 false with region | region
      · exact exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
      · rcases ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 false true).covers_bisection region 2 false with region | region
        · exact exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfiGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
        · exact exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfjfjGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.PortableBridgePair239

set_option autoImplicit false

def indices : Fin 1 → Fin 409 := ![239]

theorem exclude {p κ : ℝ} {P : PairSignMatrix} (i : Fin 1)
    (ha : 3 ≤ p) (hb : p ≤ (31/10 : ℝ))
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P)
      (representativePattern (indices i)).1 (representativePattern (indices i)).2) : False := by
  have hp : 2 < p := by linarith only [ha]
  have scalar := affine_scalar_bandLower300Small3d1To31d10 p ha hb
  simp only [affineFrameK, affineScalarQ, zero_mul, sub_zero, add_zero] at scalar
  obtain ⟨hk, kBound, hq₀, hq₁, envelope, main⟩ := scalar
  have fixedLocal := orderedChart_for_certified_frame (d := (693361/1000000 : ℝ)) (by linarith only [hp])
    (hk.trans_le kBound.le).le kBound.le hq₀ hq₁ envelope (by norm_num) main ordered state.negative
  have floor (i : Fin 3) := stationaryLocalRowFloor_of_chart (r := (63/1000 : ℝ))
    hp hb hk kBound.le hq₀ hq₁ (by norm_num) (by norm_num) (by norm_num) state fixedLocal i
  have pairFloor0 (i : Fin 3) :
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (45561923/305060200 : ℝ)) (d := (157200/1525301 : ℝ)) (c := (1/10 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have pairFloor1 (i : Fin 3) :
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (948928811/7626505000 : ℝ)) (d := (101700/1525301 : ℝ)) (c := (1/5 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have pairFloor2 (i : Fin 3) :
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (759309547/7626505000 : ℝ)) (d := (46500/1525301 : ℝ)) (c := (3/10 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have fixed := fixedLocal
  rw [show (3 : ℝ) * (841767/1000000 : ℝ) = (2525301/1000000 : ℝ) by norm_num] at fixed
  have ranges := signed310TailRanges (ρ := 1) fixed (fun j =>
    by simpa only [Rat.cast_one, one_mul] using (fixed.ordered j).2.2)
  fin_cases i
  · change OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) (pairOrbitRow P)
      (representativePattern (239 : Fin 409)).1 (representativePattern (239 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (239 : Fin 409)).1 (representativePattern (239 : Fin 409)).2 at ranges
    have pattern : representativePattern (239 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision239ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 ranges

end HlawkaSchatten.MiddlePrimal.PortableBridgePair239

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 1) :
    Lower300Adverse p ((![239] : Fin 1 → Fin 409) j) := by
  intro κ P _ state chart
  exact PortableBridgePair239.exclude j ha hb state chart

#print axioms solution
