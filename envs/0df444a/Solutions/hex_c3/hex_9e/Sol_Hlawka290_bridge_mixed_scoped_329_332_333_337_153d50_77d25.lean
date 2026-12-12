-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_329_332_333_337_153d50_77d25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-12T01:35:47.144339+00:00
-- url     : https://prove2.me/submissions/101d149e-c823-4aa3-a1ce-ca45ab6751b2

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
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay88_anchorFacts :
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
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (153/50 : ℝ)≤p) (hb : p≤(307/100 : ℝ)) :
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
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(153/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(698357/1000000 : ℝ))).trans localReplay88_anchorFacts.2.2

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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase329

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[809397571435038763258332201249353566943689522074868255242282476242786344334317889894880875947825730706499385705037570975019164100606056709495531198980879832974307268410060570357773630679967429610260934468094806211303714360196230555684681086241001349431173085906234217331026294429416194613658947023019785830967660870887237014298865406688511016918271497823286373361412350883028922227431764483227340208292602820712519,
  171860692473576894332377579379205882429235529045831872134318407744230716844397701533090653716749091364938629248844214735284716161885527480427263002281457263437927927353693223250323577146624577572261766670781210252873604579915669969467861289516820994077338744804845194693902288099570914336439465765626748151670360264932243700069624251096975935815583613312447541217362568641787478343875798223308815150823185888333105,
  648065593689098086992912599800268435069966221516732655369816620102714176304877058861451668939785709358642091229113333661348171422625939031018621773724572640279336134986076981500125029072292908122102236110723739563669360579576243250343230301803119802010830309904966896314995156310697580638853415848241860578898728385652762743638260679807612555905164502713845090798345059805800147631461727648928367417607859807600147,
  736064634847180057965324429159945517362053539349735262729543219905442038204692491125983727725866559248585251075594084441291667952060595332265889696452432533231580556246545003127466110425060638642632159037819294219127518796485163510921221159800974961255348390113015788615233673198071260060143930516055334514718135085627419358971225788787956588348380293300820934688284816866371842482217711568441489137873400180678940,
  85851252815577080431021857441108825871223417217810906735913799449930974910436162700781544630149414324311080300824689010102919189367678935271246883739827193146234074342027212788793813568225057025707007483084214028779685082359349767422356185109464637946082286008335250228763295153621746927086139871354299532407971756803059789078483933475945587213960842231916187992627036007374278911198164878170874786359655479323457,
  2117534447064772180745224]

private def localReplay425_model : ClippedChartReplay 64 81 13 0 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP307D100N64 (by decide) (307/207:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5630816269/1250000000000:ℚ),(2812148023/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1992900103729/2000000000000:ℚ),(329042381/10000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8730326627/10000000000:ℚ),(25729587891/78125000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4215687711897/5000000000000:ℚ),(2055442521387/5000000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(92726265269/125000000000:ℚ),(640519905631/1250000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8877158934161/10000000000000:ℚ),(6195221681/20000000000:ℚ),(150896035847/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179367171461/250000000000:ℚ),(83868337627/156250000000:ℚ),(150896035847/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(2055442521387/5000000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay425_tree : ClippedChartTree 81 13 0 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195893181195825734669259401543883802358355955208766740468371115172480626751616430641270030000417956930657841842115751064174844085117939065989438596507510736116864034803919815742785660164838794282371300084041842661815404132379601245431915087020162 (-1840462419773016111/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3194784832171810317731452534108147826872704722211177797889766046648172011696905382706344785753823113375268147410059889079904660717388403716934379008285183594302767995619749168480636824340337328546551998890818301058389650624111164483440191556489346 (-1839824181288748011/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3184108846173073687612491859432685050069712488539493480054032857551468406280175864917127338203614679753943228084026956661272696113885750183206190918286697538428553070021556555375816085208624245506552804483537453626780486173376597586218089266217090 (-1833676032231029223/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3197252205887427758230271998660871536026738873046973630457926992288448673535567735494838690185434703312980772323063051376984414537937294389976132220386878007253931505131596520229385235342245065928219907524105403534646382333320418551082600429359234 (-460311267509683911/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3169149937200849048906104336835464859523561706172081650037149097316148491106758430094639048397669412360000837357397502545901847161639294268973463277345829345698646778224656681561547404861505345213125738908284890227097795696129375723012121096929410 (-1825061428015536159/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3189439324632740178925916012820776527778854216292701855866358670527670551642035531530039589067427127430444195218448562694694869252449402642686086905224514588816155215028907739308179853294628899462293949045351911951860558744873236583386290901000321 (-1836745750261004007/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3180883767223659172018463714868375373393890651757143244936827301331235530648211332689266693525921562462213489887994369635240160967980970601054527095106007998595905535334762155500400812238315216872317568115564215467569599573911900512031518604099847 (-915909364215463630989/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3143036455912740058584208100002758380803478535944817640946821773896902690737693979329151214306371543982728587685666948156620423035634713040921337640660102190580535247317246768305936942463930579725486644998413990033587521261773423156838819776659721 (-226252896184657251/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2925373346375910144493134946734030695184482033096978471952409162897086747247233651727357540623343257821898344221489036441744351921281794248630483419881905045567654036729154345280055172968886705226313337486244562044974972878402443908678272163426571 (-91809272329839962673/25000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3012358115591455659589458285132680744386443435197760044344900961624692067379463600656949993124338337429955058408397780645192897630029464317499736313048208847545743047393917264880434977013974856413913413022471800685937054662724510195413464253644928 (-433691905190293659/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2824273823187184485941702745595155781091337566529248894016569408581241420131261046111761907223666018892769736418369108598287743793416810432398791363437720060920083844757815811777822105030865454115007792481794815939146946186540303479844976394993928 (-908569646384491971/250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3022072813540739597280303845276476607926898891324995756392757732332340219887603559321152363277099102155497865309744419407997754610983535339321870637207393596676053779867534809536438473252271927250129741015970743110934021403983937242595416321794177 (-348072441490993034277/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2761284763457092252293493878249077097578783049785435271359341642414191595184877318642199294177444708050377793906744541546090978379440153648283830102111646549646621714574040378711818453762956417405460968130581818541755809979633612198214926006227073 (-1810911998383375947/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2312955942286247828595495420017605753278460397286763604096980264228946732809390601019794118144811024197458771353812380465056087589918228611284434532691276894980221338010758228588840673816081090989409579942887936266240508898047221380635067265810700 (-365234409074181439851/100000000000000000000:ℚ) true)))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay425_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤81) (j : Fin n) :
    Fin 81 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay425_supportThrough32 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough64 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough81 : ∀ j : Fin 17,((localReplay425_model.core.support (localReplay425_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 17,((localReplay425_model.core.support (localReplay425_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_support_checked : ∀ j,((localReplay425_model.core.support j).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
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
  by_cases h81 : j.val<81
  · let offset : Fin 17 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay425_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay425_supportThrough81 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed329Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay425_model.core p (153/50:ℚ) (307/100:ℚ) (307/207:ℚ) supportGrid310SharedP307D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP307D100N64,localReplay425_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay425_model,asRow,Row.eval]
    simp
  exact localReplay425_tree.sound ⟨hCore,localReplay425_cap_checked,bank⟩ ranges localReplay425_tree_checked

theorem exclude300Mixed329Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (329:Fin 409)).1 (representativePattern (329:Fin 409)).2) : False := by
  rw [show representativePattern (329:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed329Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal.ProjectionCase329

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase349

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase349

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase387

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase387
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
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
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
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
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(307/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))).trans localReplay426_anchorFacts.2.2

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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase329

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[815639544250056607197467340952849571465364917273516403796405779031583685200927755748534131821619343982848981243293423201338532575089343235310437425891667620675425964719334915166601300126144262736223008837185785265264489794285133729299274693081690150815840011118430628613326763804648569184398067790349076821649397853878366505338201397914112129665034257282663249558878417071901131300084085446268754055041833578955578,
  121869327968740112318271889984512531660689599165136225828688918666159693805482410325115346129516803874625619891318887942155880357348105855399619344866770073878417090093148619316093111465592461440884310436956141171675034883734736234740330914753753769910922014717120641100305771487989945274792189494963299403163698234346408298594382508489998949651944674525806242067358066900514532589451151211853111465737119098041957,
  652220126155506754028322229404841166491128733765336286403718030237096202264576303330360337992022083942100634758806801066913597663719474149346021603817098760812018687003148101871991363469759692270478444384392353818469555224765975542351168505677283438216784540461185539931864042667236615823801992966655768166697899519126395453459317068337789328503834240994720655076883017142010049132185552051108835307739738529170355,
  113628015426387038789596585360855206931879645563962798277101897986303857419443370652799151091280866784043012499238107692417122833261459375365800006331621611007998342255417295986036082094945143886556371577027212706341664806257665592097106298103497863565541749812575033071972144264389839556916788742492176721343348081375244328097979299066981534945941643598289653619185640628780261647242119210176431418754586011917784,
  1317972720885653424616672857163739948411167198684876319308131624881759151091709594894055265968250263274614978099674731764944441304]

private def localReplay428_model : ClippedChartReplay 64 69 15 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4366743444737/5000000000000:ℚ),(819891139679/2500000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8431567820347/10000000000000:ℚ),(64085028191/156250000000:ℚ),(5958582189/125000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7415544112719/10000000000000:ℚ),(1279366377963/2500000000000:ℚ),(5958582189/125000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(138735886501/156250000000:ℚ),(771354524149/2500000000000:ℚ),(298826225657/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7173612360331/10000000000000:ℚ),(66992465803/125000000000:ℚ),(298826225657/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay428_tree : ClippedChartTree 69 15 0 :=
  .split 0 false
  (.split 1 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3215406760776609878208529062676617440105735601088289955673407683275083597622283249388075021606699321985828001842369844376056684726871778477235857088960479994140903562098543028389590655447232114596873593265174781204567934544073156123731778825113730 (-74067999371723499/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3201494599835690041299185609149296076865169433307628739996351968251334097664497090663092061277979382666079728369515397153344789839053568599732664294872245632473714880783705364130534108508164226310953073728373839035736403340565354748442647541280896 (-73747527290446893/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3215343987671987371585992362281851114698318999921093810467096609817275649789549232297751244090781112874238954536119367908463993977790346492856196684553638123979590319131781334584686504693689786676909500148170498643548193483382030624546554844143746 (-231457980420225031197/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3188809040987243858377974193918973467693925796379811557608554768756854800664160105604118585350404477266641570554101618841229482660755503942169644055327479705246021375244086762507050292802917196041245447528039191909530645590929767028235122728927362 (-183638279970369/50000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195160533110013188412787488967968353627716369650226634035325564876644575577919081000216359557534800321287135287667078329027831325727451815267764886884094141156388357564437366051320947849826369194149505985718555472913387953328490905567438588117253 (-73601620600609197/20000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3191194965948440222938051914489028126870344095102921142789478723517631755516286089630030855979531225075205120803330368656487725700572162107920051353090292120347048987388232038784037245681957320116461913398238998401008250821457867982893938435195143 (-73510272764104071/20000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3162098511938079491452202821797381359430495344164655084991269209149048561295916652760755218883009189052509651787007493922575438803346039789753278060648102266363537663524861831680142074758370455544927596169762501141051399385689582070527346436153473 (-91050030987827546991/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2923276750728465383541031497721918170324773438718927947988850008874529347310879677393643487106733789513827656085892818222407174747998597888512049364454738232174958887993065512309745606565663809436889765452028059269489780607682848507022344821981452 (-1475603604371224293/400000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2814681311392995881032003915591949864071181739723020687434501220717652526581629006366600031254416714612017309733882237033794192748888198239856361232213804725864983312095876676852599191080344109695297844953515573538221118658742326810314030419665026 (-18225178489882113/5000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2774507930969190050396530150534752644193764938430147793056746515328087773277995724302942266716404681643352813342868671882003736448129593913941503186032615303996048200738238994799300100485228209256581649232646184571697897181157024801472746060808457 (-728252715031263/200000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2303968917458882778770527196075833597326811780576408442416969124618658275197053779129992495895481536833027600108699142098788422908819143485749347466066574281202454981234200494267408269310948526064367608484419481830396649903649827831082877728882957 (-72093979529417187/20000000000000000:ℚ) true))))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤69) (j : Fin n) :
    Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough64 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough69 : ∀ j : Fin 5,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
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
  by_cases h69 : j.val<69
  · let offset : Fin 5 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay428_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay428_supportThrough69 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed329Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed329Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (329:Fin 409)).1 (representativePattern (329:Fin 409)).2) : False := by
  rw [show representativePattern (329:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed329Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal.ProjectionCase329

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase333

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[963518832625643974342996443613427568413192304917595707628502426823586397033547213069359414750565307957366209703219591861254900997495848773209512741216865386207036263460526518121987338742180162912904342123397471895515472648549721683527115200551792547900817605306251648422493444500128693305191853767605165022779987980335874390056536961625900004105534361776491648399258629982625087227921685212746837249648069674265762,
  872098064135976119655208654362480358562252710009300324399998108209550851454853585551001068138653173103108638961233657792971598366801522246267872503191575567985022820682060709926923716635091720089870362071132109258228896540466358249901740778778540109415537747261072661339880530076733793090580755172891746326209798844405930476464615247446869933209371458533157564810521172512788413689246263007749702868655675440091622,
  1155529000963535701084366969601543848499356928914662692488035847035020007314655493804901899020649664145441258586808040055779715111207373758468421592145291561965394937748276399863923048762267644670155525213685266071919751480067313878149596636104386611383823438634650408629470339438629338299250954088872535159715893486322487355422056423053061849780603186338384025963249565979141348371595844697405711453402034645751051,
  541208757997007237027595534335208416981927394592307999766773249064770835066064042327169360179462243622611483317758315625751044789830939304532033762790662491385891056579571893447374815733075771738274867193725172729881512511731951824804067940973118198337435723574500969980674685718030368733287642278290836570425468557700946360562872802512345787414059456071345152364476422106250312256110523866397699321297548477915058,
  1228364287642954670879865471711801088759834142823500092058061776268554024637421739649916307250458967772483314638497354204608665005228499108288833255907050778547851477012750093076389591150823859991335765881685338678869911334920205726395967246259742216790081670526460189283638724300600457296843506587313388689804675228448131850510960122753523503375219864741120564986959247928627286073641893043547159278295629858698901,
  956598224231492764605443390618349973999650943132441344264281868866554304502916332440014618663740085900065808542955389362944854254428829591226488777030929502531529368789635011793420559355993380676365508249146]

private def localReplay428_model : ClippedChartReplay 64 88 16 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(75029642579/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7824095240469/10000000000000:ℚ),(2549173928363/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4366743444737/5000000000000:ℚ),(819891139679/2500000000000:ℚ),(975740086283/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7173612360331/10000000000000:ℚ),(66992465803/125000000000:ℚ),(298826225657/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1153578167493/2000000000000:ℚ),(1456755991817/2500000000000:ℚ),(338456930313/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay428_tree : ClippedChartTree 88 16 0 :=
  .split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214833754333215097189214938119420227391811732210105807780729337100876630795744629283519732564293962087652959649562591243191731331197099632571030221316371621435988653505774702926947589201349268259704661572451889708866692955553499755044041343664384 (-1851370011810669/500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214144839045187107949781281394391525190547104690825168424367648021470361588100706177248695407665958572088120458918226135771533962445018237270743569662173176352730385967325872058751453926981033073187721761455412430381252866287657569059532748964099 (-92548664955903901581/25000000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2928856029476658536201916549875766484957267086111878833989990869948118949713062028581624007521021482130713379396068364944905373180114151615207545619757310432852246279045096826927118574699348137280891756005116551663433351952238382040877251325362433 (-67467204827861193/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3209881633598752571407217179216973985035992320112771072747745536668039029806328297942186454437745601945333932961352420931898234920892045473527180230767438581003283599972424534545573100610578639593444047003631936566420387810639069384860648926380289 (-73940725621821183/20000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211691895329553843744956530426991623663097630865335769031122528471697658704233015300122797621205162063887271267857396248677975294451658987385498263122732827730666333606359666680543404024905217481757028575987213909708492330644712765723411112927496 (-92478035264487018561/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3206899077627401872138925404304876625425481734449406404808924857104781393259253679181685570129588192711869897706177292704941191124556322704291428834930798467011460221667652868716826817283546186140991158355883582565574681688797901885469695784591624 (-115425034101162974949/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3205375462376420289062114268011944062648891744007847096547046691106371058865707354406840728104727291439986719079061319759183735686744925402874363458238535111579096925461695377923486401099470962802043112178971111258985465427559077656989528865145090 (-36918462127072539/10000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3214019032366629403882238509101110421900992723889558077109129450020230633207678677687695055911014845725836826509485177546204038002688229823664193693211537802804455879635586060601308405934758427468228005064222554066030786936618401319363537365643525 (-462725208214674784227/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3210903663092179559107214947149189173299100588672662565680460117815456724403581180794667157918345637206418159494803914383951765700549860619806184043176095400292674343980109180564591019239725377706898742015066636214695963755986477767277868386193538 (-92455335408089549823/25000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3133114502530477635445727997497043881726665967438604873367303745071209213189649329395037166354273368796260498665617384948873062445047671637885352202927431395149751328102958035514954683483447154552200441091194108516908337503735081117973889653965066 (-74064062888123133/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3205271847683397075366291484354745655338090230607993791730887387702782329433506314424967289948876898664235000089641745813838202471310925183342957661800986067091265755971025300332059700704298979568103635094646818577201171975730906349202327571832962 (-73834539500856081/20000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1907823169784883179240523991163089581378272514151676627421380918029663442813328445006224522134671406096832579674803880705284198587568639190284744766813991868981546147277674274538651579062327420815892066393281291011152801619782320198679625396420879 (-184482345066366919251/50000000000000000000:ℚ) true))))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤88) (j : Fin n) :
    Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough64 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough88 : ∀ j : Fin 24,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 24,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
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
  by_cases h88 : j.val<88
  · let offset : Fin 24 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay428_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay428_supportThrough88 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed333Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed333Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (333:Fin 409)).1 (representativePattern (333:Fin 409)).2) : False := by
  rw [show representativePattern (333:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed333Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal.ProjectionCase333

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase346

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase346
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay429_supportWords : Array ℕ := #[925429821906993384284526559422649019547340698525694969139286096116217849444994918938733317008369812067525513027660079372615131214739141049869816162930857582131877498399997068591634268953606229881426841020992211441921876748415021956442204751278574911705811665565301760801194562605694568485719294076946501650467144551205462051597115571763967797197832246276952549687783136498676011401141810367116947141463852889988673,
  953558357900063886024056920766418037402152051949042046051767495548977826265443148575213398166663865749507697241464744231780301746741925845917055221953653688319764217197419661936578327316159346036847120165408128362634899645178388470888606877709527583295525386056247361119405258045766976484308188385779754814304074424078626685467773536210479518586299300573252967280847953097728725242634505107788816102158639813707021,
  978529978712504255805312194569364360150664458844317246325792803276835345988547124390960926061327651927253544880024639627808194832732955390464772596207538912367742618252787159583424571561375542256520163652562205319754713563205221769910925959293367409958881915925733970122331078130223027415587432921462281074955308374157078447377322232355778132914869146181995788109700920121647773580764392902722873465030770663881741,
  996695826026474697174661479475016020320670366494517579979930256985989547221528455520281808889296045066107973917025029397236794033990920049094257282543704647745623798819885042735295135038273988693650331147379692233741740526733613107479333880660506493345774620179870031814868598766652464227456791461908963150853299117058520042286823510870448294706263993462833450193343617548177772917346411030875087301625456685330797,
  962153163133131840982949980855794193097995524003773707399342683384633319816262973615651546411106357737454216357910330147203742624920373478455020121492102077289872944137662257647166059801330261337484301854892875835790741572670195287488394329986794363331199889718599811552771797416865318711543133950401485620122892394166154600281642558260451231134124223331444483888498851755550247898608880048376541991833211207564799,
  606065629565414320445687025164920051006985948472160054841209595768160351496619403865427089580604196812489593815065400342148766583315937748750034494668246456032217938580054138032548179596178043625692283673534327313972060767103529521388004956743575065844333961704195989652028625315553360915350636927949183258617138826243894927656904310136159266203914877000066808819351815760601497624745642331286859349127391556671638,
  982422934592256283902864322559245268645787945702398888108448558374218844994588885894135539803590225142721072127221663936792840920697616989448003690579622680418616029546335658800321056545623031806752407870990736414327000848637546851105931103776412397658495871156134183239624239239478682215474367388254755759233944905555196087172789550606268667410008691389001607334665326788880543409932849292938476239775145992452560,
  1562378209590159789522877405123561766258153245296857146552476669455077544798103133940015611476864984264092521421298905360294121395]

private def localReplay429_model : ClippedChartReplay 64 117 21 0 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP307D100N64 (by decide) (307/207:ℚ) localReplay429_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5630816269/1250000000000:ℚ),(2812148023/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1992900103729/2000000000000:ℚ),(329042381/10000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2145551285221/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8730326627/10000000000:ℚ),(25729587891/78125000000:ℚ),(163588165597/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2055442521387/5000000000000:ℚ),(-1327686095283/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(2055442521387/5000000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8730326627/10000000000:ℚ),(25729587891/78125000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179367171461/250000000000:ℚ),(83868337627/156250000000:ℚ),(150896035847/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061466181267/5000000000000:ℚ),(640519905631/1250000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(2055442521387/5000000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay429_tree : ClippedChartTree 117 21 0 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3196878380328283867591639556798761959822469620282842723387372564776825025651980676747720834324171114011923328295158820292198722563175869607042894404839151325729473341233107216250828646427188147413271988450817956780129468884341068463114803929645312 (-1841029771725001503/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3197230743215971070447354584159704384507442219250826656414690735964543639036750597950800848966108333122249034520076788736993086313661342224387540860239559761817504950934363571813978105370214855339583721233430184470727241081140235045921840641048835 (-1841232723060991581/500000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3164699219895421597294960081061842972487655289532363175153114187010218625054216114709718762581846555046039817512883691396745883901852856017794296506304931290184603032417026653443862066227884987535700302761040066396999340150561963727116656902148226 (-1822498394608122639/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3116994994389892663038705658243374936067904329735951582228391726415967985641332778666023134018109126716571468183461568858427099503294108259168018893450667381678279320192438803537656897536340116009630265841214166651805968275486177171421781164179586 (-448756566352841259/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3187345411819227099682940147515046761971518157593967564894128207295861159827203162724709463770269028235495023168749021268109827011603021533759056182975342754650721024473425493976614516288252781875764742326176845841481509199205309152097093665652993 (-183553994791433651643/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3192031385008864646159124786411090554013370818509737669901890381197497817729460855862335433470377990546891570414702940699862868575179300566690614089730470876764615182740487877428254279990655536792955643483842833001825600766724169721419461804925190 (-183823849867191896163/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3183226089621727341951401623328792827842144709967706806804844614644804977307079471552215528183649538611432908150123977994565884650121655481770326846221449429973361105192826377002308498942039060303421547154947224717656355682765615511497027123462406 (-91658382947063955261/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3128116747572240218156194191697696623579831940470481844237932830586339859588261873832289122664817400017374925920219593525846305031181076532357797222650191183010872842006737480666025347612017278680037982633175505436332181253669685594136973078110338 (-225178890566651957637/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3192847461415882625596988510290635718593664945623359089776694450552951745166596256264544315198741021417659011928842851028506692767676400131322008462365985210656680193311376116497867238687494259080175370333672577965425025144996688325823223040278794 (-1838708442334156941/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3097424840874155415430636219339154464479020016674826435627788191051436824002197188759485505201229955804072419888760738939874363902323403945208311099266893394615697128630883611338864854689824291359282541409256001271698143387706229375581140268155010 (-1783756116923480853/500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3197126347115006736737568717440597342479267853266607454415948326519424789572251325965151092194310592944007849980408912419110366514350854337273068039008786077277537801919773459654021987049500011539845127204125046808667264980526444936253410321334536 (-184117263087742839/50000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3182309810669696561375517694059362748489533067939450776762852577755723541821891318794539487997353128256018700347622616112786634149671502221305368263240588125394378783345510075570808548418014892142624661002413316670543193613575680966950723678077196 (-366528002948225601/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3104926331064213510747106026840106501287962347367342123892768034972587292943571358788482035443554858117237045212433791063058584026025653852962365010324503617840772651844948623005618926289219892500287275294191156823986369468368290547905660087734402 (-111754757397282856401/31250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2983966048746361248562837266037356864533435964951848652155187856170969691305539465951747590624111465515646800836559552344876375634000853451539992630309861645864551491242898389666382082696280410303213248400263989798304498154027225186738372459331857 (-454779083690458158117/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1517156003422366778599147768957325705747341048431517497528116183646225959562669818206803036193346246746860150380640513534368203714723486981176580861818083315101915531849592675339246968172976704067810646393164300550068649918402310784907444178092306 (-458474080490817118563/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2796439655565284333256374585404922848580648995311084263397018443570389826905797597739360635193113811617652551339921437314068644531265837850777026195877245189943706471965834643048998139408832014979218418397981721003618619879905586852042243582275714 (-913235311314960143307/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2576768692276215713337396539877793315477061193158269082629150399602093960880287755232041318309102756518464207620442828869078125321799880856167118561913511357772854624530122952919084928825093414613637986496647479534517774306332909087149834367451412 (-459493730843442126723/125000000000000000000:ℚ) true))))

private theorem localReplay429_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay429_model.capPower j) (localReplay429_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay429_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤117) (j : Fin n) :
    Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay429_supportThrough32 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough64 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough96 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough117 : ∀ j : Fin 21,((localReplay429_model.core.support (localReplay429_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 21,((localReplay429_model.core.support (localReplay429_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_support_checked : ∀ j,((localReplay429_model.core.support j).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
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
  by_cases h117 : j.val<117
  · let offset : Fin 21 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay429_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay429_supportThrough117 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay429_tree_checked : localReplay429_tree.check localReplay429_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed332Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay429_model.core.parameters p X localReplay429_model.core.orders localReplay429_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay429_model.core.signs i (localReplay429_model.core.orders i 0))
    (bank : ∀ j,(localReplay429_model.bank j).eval (chartPoint p X)≤(localReplay429_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay429_model.core.orders localReplay429_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay429_model.core p (153/50:ℚ) (307/100:ℚ) (307/207:ℚ) supportGrid310SharedP307D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP307D100N64,localReplay429_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay429_model,asRow,Row.eval]
    simp
  exact localReplay429_tree.sound ⟨hCore,localReplay429_cap_checked,bank⟩ ranges localReplay429_tree_checked

theorem exclude300Mixed332Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (332:Fin 409)).1 (representativePattern (332:Fin 409)).2) : False := by
  rw [show representativePattern (332:Fin 409)=(localReplay429_model.core.orders,localReplay429_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay429_model.core.parameters.k:ℝ) (localReplay429_model.core.parameters.A:ℝ)
      (localReplay429_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay429_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay429_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay429_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)+(localReplay429_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay429_model.core.signs i (localReplay429_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed332Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

private def localReplay430_supportWords : Array ℕ := #[756877827428358338355117368797987116443043697797215875396531069822265410662636053365495492364910102574118852336632391534609038603011723959109297924196833832362424854026806431182557625023639345765360259136387126768871242444983229364480402463435613939901756903794342153608344067262884835411252753117021147492182548731377137610092018972425161505049285395417712127703747174641350630525177409376042454870580112919978768,
  947918577786831365370922424093492897905789532255040653263941979117075901325591125057065251907453204596317259513594475831045822417222876020384901938514085458103481242924470929275631035780926052316426902822384893673327412582379536717581378280399133839294446597600803023156158876362075087896292867476445492121122973983857417814114497942250345663187372134920816139681295932273968154743367427930071069931218176454467721,
  1039405711698079366138593617108846513683610563923341005015792216809433054298511794790855966637216421102026356619892869699091112913925686399274618483954155984199128986740619273757719654712069512876375262399963954606168259990134021779623403417038352932093269089641090846616758211179113246788560660029219287608023031955988073653202454149878039957017832670612018058022243681861558608575036064428443347393441779828392582,
  569406355913187954026427978793262594360097419775653197561494247421255520472684732241622621383521297574562715990516455197195074198690284177370640567931976998964715207564072109453915319897491806308437912949687349783566559362118958467598467956356371042380649227389553420473280455523127254360367468989777734628079451776967511529187206071829530016584850847999964501995526319309729215236794365212746885616017781720626174,
  1178215555340708684820319172854845549534150786899634562723922042197715682946643889107408594097082424420854537991214252696349186056666933227411273644669017978935318270319710636635459930676472450463817790722134764204296992422059910731772899702898089320504431669513599911644724998056420414084034450070751600955126683979939417208069286680570759319343408432906770734086751749195550831406480235787495228706964307162844818,
  1223299108660009001004933117151396474506213305635052103384000641590810904761775151338627193375721971490873552736300438654410083826841777587482427106388848041670708842000253751196622654073395290493765190132885405696923997334083248879506646466625628480621635397965736591137565624303523896593978636471993592600536832483207036296320215760752799381213900842534209461193889204045732289302707818170766170740740603006081971,
  4957831971076635434816357039253404639901211369611373517639826737638155224896182715558468193623478721257840151865067922530916389668111409045944553154249695345447898251122326209933725323358485003161478158393505223111465745470385949140393057690114780936345270168]

private def localReplay430_model : ClippedChartReplay 64 106 18 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10720632010019/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4366743444737/5000000000000:ℚ),(819891139679/2500000000000:ℚ),(975740086283/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4366743444737/5000000000000:ℚ),(819891139679/2500000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7173612360331/10000000000000:ℚ),(66992465803/125000000000:ℚ),(298826225657/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1153578167493/2000000000000:ℚ),(1456755991817/2500000000000:ℚ),(338456930313/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay430_tree : ClippedChartTree 106 18 0 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214529343846195622864769399253209863106188541172936479187490755082361675734929177135954206307132643221627084210149686724402657217925422298901670062883738774231475318953905181933757987518424013957408241843557879526091132451900610349078895868543232 (-74047789253966397/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3215423040108721389086782189225396659758364684376170549840972645928886900822701349370254344785717990438692105935248224481449052786335986758385396314173576955203079600497394457628961253260671778816272855488914882507678065221693457691784921823191169 (-37034187606213969/10000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3183133414639882880850224364129474711398535688849766684208902507274599474101683906874372362427172487603858860036070458594437035620419003050053448667118973258497912561593986755763756999174871910328803152202265502913644765213502529585310954916315265 (-7332457195879539/2000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3155267365573976040810601541827717798146427107362900711829404104874916884794152964065049627189343667564559836543516787412751703211732225066425377771097521414958100878732735130525246360290737942591137109060913599116042149283725475753556517368660225 (-72682667248908423/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3207582288637458089343955288614255457078951239000760391623784721840897673785918002577272461001588567132197605692540291766247530061460688718123240877600801311736492695465829239596538759292713655983189243042199779724223532644849246957819417547538689 (-73887761492600103/20000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3207159572988117597361509481754583053758049078080627554390160339261457540780615990944960927853247321005492180205267342634465830169623626094938000407505954750379131361109919656071802992424761172711821943781929444583409257171941143797251678087622784 (-92347527891185622291/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3201393511695010392684771282506677131432864184500907912029756479659743288375779424928948707796180673201681118690818853046649037055495002030163105191555622193245300735677005753267187613536485665514494862525195532768190140616970571160539531161837832 (-184363001255754497007/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3100621372386779946302537267841498011572927276347051005086311460681959414527390471232475507068687076125919119173292761575740685466301083276440396955456043063295177788674274011723855385474489713604027038402818981771780757846868034421739388905627778 (-3571193971686279/1000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3211540510564382309370820951130068550782189644984830127252283763665785760970907876790447402342545378366167816284967562573915384512680673662705790491647276951890779081468218158026484880649422828791205642294674175903499171110194536558622609607975177 (-115592092494806264199/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3077921445643541007736066533091280193764095219665007940577189419334381568082567448964407576841317248997874241422644620569865096732094113961117392189699026627976551166519217932789281447663709825487363946458308996522159667571356081504643071656439938 (-443131119728945512047/125000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3208597389647139160016751590765331968746500262467993365302966982974847053414032361096369732498447097871218275531526113625878234899768840231549941738991536816685203231757395643077223322804833566768689318339473674034576816452204495888896484869701895 (-73911143575223451/20000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3198453959207365251110523034043330192673671920490002766109704644562308888990923660255756756885279527742733126181761281922004015954566878609289098554443908464412320168614568197677930932412875959500789874622928115587686072655925105744010724207526156 (-18419371354970769/5000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3114212999790156541211964103431910441985353911755266104444274907387150978258763975091693107873001733990180391466892777410588591176261434825241918292657133485221843870126136547980175755123817514770925977212955152557712596779696046053827354948763778 (-112089010012090064107/31250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2756694747162653166867271122987341463233892475540800358166639431081467888208755582694266921891578488624351632827095271994907449761507121595299199361040933197780748418891428962534557304072738456938466978816461469310960395350810811203713746570489984 (-917065858774473015381/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1413467050597584524901509319713396611178686538769129979387364527596993160046577561343595234486345292150511835727028121902147795704460662483726140334069122245244217622137966783167665601141907463113899481926873948595411892303416193876678978762998031 (-921560497376824713441/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2880729635307347521624063160895373831371304582010481441691439059845044333296169377594538946789101001042431811116406850564712277587021288959851098753711724358555697694641251483879998041116633582964043396484362475939245704623336203642620028708397186 (-919113677264158402329/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3076962658099500168905594540292360868344960864399491794336854113031510891303636823522744876123259873610565166551357967674966710930635547093949037456739412068832780096598679714259309215120511577602409110402314298435687408482234653292089130729484561 (-1848671731012513524873/500000000000000000000:ℚ) true))))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤106) (j : Fin n) :
    Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough64 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough96 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough106 : ∀ j : Fin 10,((localReplay430_model.core.support (localReplay430_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 10,((localReplay430_model.core.support (localReplay430_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_support_checked : ∀ j,((localReplay430_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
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
  by_cases h106 : j.val<106
  · let offset : Fin 10 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay430_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay430_supportThrough106 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed332Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay430_model.core.parameters p X localReplay430_model.core.orders localReplay430_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay430_model.core.signs i (localReplay430_model.core.orders i 0))
    (bank : ∀ j,(localReplay430_model.bank j).eval (chartPoint p X)≤(localReplay430_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay430_model.core.orders localReplay430_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay430_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay430_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay430_model,asRow,Row.eval]
    simp
  exact localReplay430_tree.sound ⟨hCore,localReplay430_cap_checked,bank⟩ ranges localReplay430_tree_checked

theorem exclude300Mixed332Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (332:Fin 409)).1 (representativePattern (332:Fin 409)).2) : False := by
  rw [show representativePattern (332:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay430_model.core.parameters.k:ℝ) (localReplay430_model.core.parameters.A:ℝ)
      (localReplay430_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay430_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay430_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay430_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)+(localReplay430_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay430_model.core.signs i (localReplay430_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed332Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

private def localReplay431_supportWords : Array ℕ := #[388660922923472371641045644281994854637735756287459548461122552347525190641657754155846245254820077682066443969745215511415144354429193306184174674053510560839916348880521983581682470036870425672856954000824111207314104802413525819402335067581878792927550310224825727468428447367476993483718856735231013783359605718442104886242952299344582461306749130865993632155444258010123683904198399009887566007719196271046182,
  455328403930222635488467821072197872118742345065432894962867469538942504024083649250686231963751793178930761203509321981987165420854005803060497680473344859630290359469498015686652142037830650748157518221793100977136542108099629955674072283150270727113410897245311610827458880157754192380487004564595654309080860336018748221110475753398419430108823262505399399465471347374664109540405929589362652505861062031811389,
  688523639355622497331165130893348735187526178574145950020658766508647246958606466633153721711020562467752771898557724081075111756160927014918121793622224675043578643677714484871486421085762078656212013886605208400170485492243133466006936122645092063088859735367207930125308533104472113517015202452764000306086040428318135840357510362763196670917700324692999886609438682272488335531510278570231175143293543219389353,
  669673887495299138416701808013992936463315535409802929412239017284078864627936183101777352178073072674787632136749807441142203342596775526962099158183592522597342503965299054994197935809786994345497128437104475185540751607478934602567510960578394809154891543515317548693425153246474296816218484485281027089719960079471318950277830317431753355067528023569988953939997729187630738755335834633853379079880012782070896,
  1145305977728998405550904101692896528199945693697085449708906559378247966243285653481318812819021913315666534096237663184880710402628931578339331462537916318560310843130908723618692427340356406522350897082677474691395157566758677832179356749453905567016919393314881415032096132664789867688993442635065412346134194352366580196441232408234058531332778012495346953946347587619218009438281610918346997092588631646585746,
  5726990389209816763952632325230006233109388442797875156703894192488128490483065031796028583511534443363185818270267771685423352812908990218570168885324117854881566288551407394054412676977621911044966414668805168083261487587466539431180560749214941997026410824]

private def localReplay431_model : ClippedChartReplay 64 90 17 0 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP307D100N64 (by decide) (307/207:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5630816269/1250000000000:ℚ),(2812148023/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1992900103729/2000000000000:ℚ),(329042381/10000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7819477162079/10000000000000:ℚ),(511508617989/1000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8730326627/10000000000:ℚ),(25729587891/78125000000:ℚ),(163588165597/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8730326627/10000000000:ℚ),(25729587891/78125000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(92726265269/125000000000:ℚ),(640519905631/1250000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179367171461/250000000000:ℚ),(83868337627/156250000000:ℚ),(150896035847/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061466181267/5000000000000:ℚ),(640519905631/1250000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(2055442521387/5000000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay431_tree : ClippedChartTree 90 17 0 :=
  .split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3197093762403852408389637779374281725848981542602241520040463122460128315008898521873284804507244558482501007101919815988790190287387081176442175178847213378646722431061110767494063950259211523826277376163220761843190082570051830848634487138648320 (-920576912118684381/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3196840377855403041705963736235989869385307939223280306528445337393285992903259983858145372859217305911131253743144480805449860490784988382125918299962526681013758637847647806388004390917852952791533498899706231642002947223307815537870678916301059 (-1841007904390710603/500000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2905180723294091595301056384844919454652868103486318773103061464026250678450749150913508983709263353516265850898379391631682159893400546744898307311854476584708427601164038398055170238137989211248366847766318533864548715786973782781181418394583297 (-1673045913397032651/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3193494206722009435383570640589444628480151673482003214084165089553853565674792661182094747004513900006679828594492579754133522788558743362918150368118215143863542000845258434018794180775545938504303097680691014898435185627297440589618124796690689 (-1839080942642360427/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195206219427651008364560026154059576377062007550746148668580984500835008465593633730421005542329706320967913814706188389838616132850088140380100044442778215710017650972470957128023101800756473605469460927576495929288603102243358924791963856523527 (-368013364444354282899/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3189639495300382671713623317719446374596573037819122292182428570573770542134936185144184448605603915488853800064947657413087284025568601115799235627713885255665271761715115610621568757753342628135007540108925532369461870835747691396629909624238343 (-14694888595052429133/4000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3190747193151113712096686727587797369118315500380722777283329055907637038965230017000181585584309131313355382993476536100810934373916616291373607235978826418740257317238242886787432117151667355302787834077986262287289751384823634895895511622189314 (-2871092157573419523/781250000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3197093658216127006157520743994918827972676618182435943473316987919465912567332407160772783866080539133534922315955758892524737869748263592234629765770737256558526775362833797049847360299339508132391528407105686535550379676385212719385013303607560 (-368230748737458627/100000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195056683994607111592455700262491541153732057298297797957281119780908124975067654821429088914948276165908732644875241302254661837939330454026332919091250151765473147842460563582107640285430525396893698541505226410454867560944681591870088213135625 (-459995171635236879/125000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3167001664441549731612135321715316398034309883980803178070401934450242771724846000215437167636452859970456954302107349589390234917024233148198911056069021542896726902590831597908372948370932913440959606234994279166885281088071523551820523655684224 (-227978036119556751/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3038943957980112098786791187359040042822164602659271328709374691793732693950057962462190631294750337996207342531683167191528307599283003023644121323929437481527651687373518636124653616625336352701935785566562324476374087344013247135998325903065358 (-18288730135327261191/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3192664872426919391256227979027030295124551502012511894128863496905177437440421903889957219397451914270805788189094492243059699135969126198972776073391300243041355303658236747292176780703874752913727013538879448778885673972038431372559742276952194 (-459650827269201853959/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1923145120886660440469586694292350598069956486377937782403990945346589796380560493340719478689773267418061379820205905538439481853580272262391154277664732755437278911973538556606538745308278177800210122794506653485305849839490406336273228503068801 (-918444131560431651261/250000000000000000000:ℚ) true))))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤90) (j : Fin n) :
    Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough64 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough90 : ∀ j : Fin 26,((localReplay431_model.core.support (localReplay431_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 26,((localReplay431_model.core.support (localReplay431_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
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
  by_cases h90 : j.val<90
  · let offset : Fin 26 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay431_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay431_supportThrough90 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed333Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (153/50:ℚ) (307/100:ℚ) (307/207:ℚ) supportGrid310SharedP307D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP307D100N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed333Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (333:Fin 409)).1 (representativePattern (333:Fin 409)).2) : False := by
  rw [show representativePattern (333:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed333Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

private def localReplay432_supportWords : Array ℕ := #[341603060609752456002570705056998586299400351314232881362159724680994031960497350314170077001853770525759597310005231161950374350467651903453150557575542889885981545708525463858359481508516353306748094506086162109263120187120294651122022440287382471181888521202811260650960046614672773836810624930633675571741290740407756105940574145589249983514121439721152687476773339831065558676032913790654556320208576001046349,
  762088896378837973759915199205858804773911072528942623763495702352323743441574567908396300541816987739926462731502882369795004376589363543792299139615698182307310677610785528180381736774663696644465579145715939221749987339181520721795361620690259188473520632900400710555254350573185177431933207082666454080248601554620050382477446938511938089222296638301926610106406397068626018307498296723617719016176840780671706,
  247358806492075315764725208903105917808327411058514731144566431372826063144987502991658914757129944405392718214450554667446557324934876914041697010741719037316298216151450240232607189897069723502224170392804824940544244965328391178994922268943981190070713231677386356045715888820993241078895640531086254171430438088827794505094492836728307707904489916697299235146352287823122712192216734391386649915999625004034358,
  694564741767964914362897391885291089003353916430887704779664942955826793923289374970231221660741155773977037592921825704552766376291784188771908481167874391958435830106827574677589358861478405383337726300992171906517251243891128490108948862071903940315519177563877634761763488312109999976799311109979702530525919545538588808329962911309541144955247863096689816569402911855856251797134926966562055390425975698174265,
  635133411370922857565793111711545945642064498195778744115527667349827365458228529190350960456298688404734965944054248647855128725420216052825551556410229257286554762471642088315061535659299372554760568509983786180495051888139104867717797568315873964785795582807792080646766649394751321432569590841511248429905996311658565288231394657318881343116988400000488964197341737146314003495012406633733179435133577336033107,
  228798154788450991250284890962806913708792429690308001423651740095742920539556348847631470107349875427020977376116483325012334565805369218312316904311552318105468616473907491262270194921189801986581618102261920851125763307876204240175999448680026598886281782342844523617346427064770836419566546656627334612531469242431845426032194490482696527485517161799057289103041704953621346272733767519849140555701820374970497,
  144142184447246833796739943794231959472163794687823052704751249463344566185457742388145975178698826738489468403731560069092393844680128261572161281658413602278276834289402993943050866967334491993728775612226071052348490343130571480250566927192871848696968645767244372214646375639097785]

private def localReplay432_model : ClippedChartReplay 64 107 19 0 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP307D100N64 (by decide) (307/207:ℚ) localReplay432_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5630816269/1250000000000:ℚ),(2812148023/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2482358023051/2500000000000:ℚ),(38099362033/625000000000:ℚ),(2812148023/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1992900103729/2000000000000:ℚ),(329042381/10000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7819477162079/10000000000000:ℚ),(511508617989/1000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8730326627/10000000000:ℚ),(25729587891/78125000000:ℚ),(163588165597/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(179367171461/250000000000:ℚ),(83868337627/156250000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(92726265269/125000000000:ℚ),(640519905631/1250000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8730326627/10000000000:ℚ),(25729587891/78125000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179367171461/250000000000:ℚ),(83868337627/156250000000:ℚ),(150896035847/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061466181267/5000000000000:ℚ),(640519905631/1250000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(2055442521387/5000000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17240292897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17240292897/10000000000000:ℚ),(17240292897/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(829311068229/2000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(829311068229/2000000000000:ℚ),(829311068229/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay432_tree : ClippedChartTree 107 19 0 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3197356758269980387159187581703241802103230142279214806135394051789202186215950504849223426530812136358727224622475223916500728086612466917598790103236955023177279791941560797945998084412101197125990389921495259514387054049924809253925470966448258 (-184130529280769697/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3196795915743540008431119818029439809518768287011978196465779608308982604764865825141401154364104702218570251169384999787959146035378252565155360553222648295511254992077915461709879922663571519335663277727535653590060510897471215404093450761117826 (-920491158495692199/250000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3186631257054693021610720084529425394201895522700947776785659919950880641433380641747907208791326034488933673621612631019708983970006822892059241249130118350920852845823420553521329928955147519366541168703818912124119079171574158426235908020850949 (-367025734899324987459/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2906658365711189461391206882408002328126776751134298171796027304782442670511646753002114625638388788345101724442271938260254423508263275575937827136437383036449730348133872214103276345372107020424492291186750894319958788139801739360479144371777666 (-104618553039502269/31250000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3197041147602467541030149938318917767374311403443512688585549476885105425685132766390044010579626616887498840401989913588940990139349159214417916891728690474295185591778404485138883446378843026613677814463768006597086063725911152564257150699585666 (-92056177434145780821/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3196029771303974610956065802040581386927573791971210919381590520632967449961732361425610574631026576235922971622806862803741864777233830079583033592021488990098418478401481191449791522880201377177579738154482360381807513502531320121293260189827334 (-1840541079658481013/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3196610982530753383626963279134622970189452343381039114105992073487995996428418619869950973292897420688246021973393663318574647549635609846784300501380181339957623872868447786883876433554784108593668209581736544015835782151610364692268602643153161 (-1840875822863031519/500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3186175618084089932851525626139726279641909325799098245799430754004186687778260834756720043262171615826640825093439236042726267492547557792312591793996230403281386941787832250054372737809907665126175090280394042333165987922555417257146218926018690 (-458716559902926876243/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171845195519095402579870127739574232022907032562522389156082152208664253987823602181390441912367120917520388060987823560874363094238676106536964528010687219683761198307375271106061427966176745240138615729904872075334795711817403850458545340182658 (-182661363100520013/50000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3192008463709251526861943473199312590320109257784257298893686098351928401890387919322168105016187008307685029308871726834432494891846670627414265981655919206403946031738335455925988869073807026637000451339501474133345118275660267904005882735984907 (-367645064949979929/100000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3165731485832880441938999053125166631662503985103273509325158148912023567869378610997820853811250898003353371298246355159886928507217128067705780842730847450610639427964120410478093785336999519010327154421782396672236646122368685457757435710050433 (-1823092876880792571/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3058844074022551531450635922479962134752332427105685968820075268748360529696796898895021478758999817730159083656710605833532133587710002590994582957321511104060222000197518508920536899829481520954021620794171879416071624570430082643793985058078992 (-22867610599684043229/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3140008343858408619281625714264970349952070925559464784565605708123544747592636587949567395808678823945550427475588035203639581051005581213440650124877081836150769226047314992816538664921380292098907920692245419397189110553651726227410657604345985 (-904139632589188743/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1716013124316240134463644732056569511851337182818261056882655312199125468003238195266084680273616483832982919013327247563851486031629780738607643633181479748683422984998687191946527689125156475880405273246760075352991250294316673246383202931732745 (-920385469552605389199/250000000000000000000:ℚ) true))))

private theorem localReplay432_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay432_model.capPower j) (localReplay432_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay432_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤107) (j : Fin n) :
    Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay432_supportThrough32 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough64 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough96 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough107 : ∀ j : Fin 11,((localReplay432_model.core.support (localReplay432_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 11,((localReplay432_model.core.support (localReplay432_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_support_checked : ∀ j,((localReplay432_model.core.support j).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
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
  by_cases h107 : j.val<107
  · let offset : Fin 11 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay432_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay432_supportThrough107 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay432_tree_checked : localReplay432_tree.check localReplay432_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed337Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay432_model.core.parameters p X localReplay432_model.core.orders localReplay432_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay432_model.core.signs i (localReplay432_model.core.orders i 0))
    (bank : ∀ j,(localReplay432_model.bank j).eval (chartPoint p X)≤(localReplay432_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay432_model.core.orders localReplay432_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay432_model.core p (153/50:ℚ) (307/100:ℚ) (307/207:ℚ) supportGrid310SharedP307D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP307D100N64,localReplay432_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay432_model,asRow,Row.eval]
    simp
  exact localReplay432_tree.sound ⟨hCore,localReplay432_cap_checked,bank⟩ ranges localReplay432_tree_checked

theorem exclude300Mixed337Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (337:Fin 409)).1 (representativePattern (337:Fin 409)).2) : False := by
  rw [show representativePattern (337:Fin 409)=(localReplay432_model.core.orders,localReplay432_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay432_model.core.parameters.k:ℝ) (localReplay432_model.core.parameters.A:ℝ)
      (localReplay432_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay432_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay432_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay432_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)+(localReplay432_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay432_model.core.signs i (localReplay432_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed337Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

private def localReplay433_supportWords : Array ℕ := #[296735863915406149154382576480820370820677789347964331301200460881929582395759616750663088099290473412539106120632452283507857586232949306844823993806872106888990323094733186924050472703007351861584953586438580424244400417136954768693381241843870519537028347960523532466583844283133139372675257625233060491791828787131735780105237783646748033648159605147537292422191398232911830129439608118942122689350874075417895,
  252953706399199067722074036392685264117385838266350664912517481614229367896118109583596480388332850795935721783962426955565261784283019050137182765781206520434914465658219670240496227003838721180007900912508089705688079698444583424333380855244533383363918329886547961441040341339560219134460403126901945915555159681953814857243974412633807333728035088274574922634860701460797759108614780012261992261717913894783879,
  702563756593448931357730321759956920384816703263490482610283655022782541120257952787357871231399144684322614985807950939582072450745164079509215441390418541059906621303644645568689926755747801824911072484597781477644132264982641350706476441794999638561886988991122024956851578810126643116808157137931432298175877566308647111239520904874247650142992196727877225670614899238006304109731660582146003688570733372011513,
  692908144818254233360562978515438335232668458667720976419887853769528900422382961309583910789309525597659613872000894911994249834132479463215611147665727967339292722991248960763356909181634863846628329231564308844917036196809016162668741360618510198948017916668851504462116538082865355084668331067945087717352398984173448862052353888216855379354088845959127508080044337327888365096474260352713057514243594341569493,
  601634198120231686268738520969657299581500509184370750611687005555384049693490654835689657705296712357822494629696923478491199632783421808259460746075923433031006864672468845227814783948780192709889604773873248431166916241491481306560832559860366546180868378040572747268004709386949288738656153907807509665356833809083955341624750790304069499310576058471222930235446852205396759710284745390388320610355666026911598,
  414006281011325105275817622501956928847228343816481569521723930551882869695315943727226521539173054696872503749967941854941791393571666026580563486970165811276031026255046571455473312119157284077935516715594949363111204954700079067619290383271205217789133753213146693390437292859772916198078525880635566668074351587706873079375214288397826379095834975486902556893831814763115437043667572596987715396712122358902212,
  2328413303946276597865148754423007635245505368499493]

private def localReplay433_model : ClippedChartReplay 64 98 18 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(75029642579/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7824095240469/10000000000000:ℚ),(2549173928363/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4366743444737/5000000000000:ℚ),(819891139679/2500000000000:ℚ),(975740086283/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1153578167493/2000000000000:ℚ),(2712634735523/3750000000000:ℚ),(975740086283/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7173612360331/10000000000000:ℚ),(66992465803/125000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7173612360331/10000000000000:ℚ),(66992465803/125000000000:ℚ),(298826225657/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6122670065173/10000000000000:ℚ),(1279366377963/2500000000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(413464358701/1000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(413464358701/1000000000000:ℚ),(413464358701/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay433_tree : ClippedChartTree 98 18 0 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3214897751643612127868084304850879723790544897439589973992348223668847894605647842514813133687266672726771862573331158961628291262597311280752868510277561947458448439561640158493818812056196915844026256226293342605400778277404602433188376199942274 (-7405627672395291/2000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214564481156625298785235254257451180420842428227208134647097347764199961580836736977622264071738029739709857345030444092444822030395687715481933532163008323740541932385410321245963547275794914600666125767926796473363401457038805349232069754941570 (-115700933260552910883/31250000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3204246536276615928939008852896863776770174960276211901346335684586947598844985647860957163300319485883585504418286257176779296648191281738753596343319538515806607044523938290218905688050358281364862560670630970409343303677684082819078875325169925 (-46131825485016772011/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2934732738134262023132405459169074180978962137757763182605291627050922815605888709886597862748153830699529064861207936427486176062179027953307666355537594653341321006870368710975040091023354541521582461542654696884677773285582195678521176348684418 (-67602578303962527/20000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214747096192519025141134980074528040916159549689707510481947743300184147577269967364525479390199933384595751986637015726842781007639744685029396542900629613549908803384434351975177822624206308012481509796899853228007418889040147667514796910321794 (-1851320094633947165793/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3213016225508559411419178964613340686732169296427450007416530007102710090370301433658943514419977700625210949014329055001442328990051045082118972922885086864642043612389998169037741283251494635350323203884175419953986585848816187347301645611204870 (-1850323305571934223801/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3212940012187345788925973048514037467235755582534619331137011157485758455067302210755690609482935436033751249572383558391659255573343556163497320161289520964631750973195709978480139018101003020311808134152301271752709514877316236029837033953067273 (-37005588065569959/10000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3201825421911127907776595185409932530909566031524201702048365197260334979568595235595687304863820423585248712109107490366596526376216334120101864465553286585506828262375025776081594851701871255146323073372788502052255878560700738205044197214445698 (-5762121021010292909/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3179237054174982463794985606211415571640349776465330953651220210992151047615009461931616837879470444023772132192393698211357798725690215102150058805200070708567724462162295308744834980610516802221964263449339655775562306665441870763765383627821186 (-228858806594605612941/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214099699713108084507792950604313760958696968082261863720478757990021594346300100277047631147931496196886815601327315118937472919301477352676081939198709978761255226063432657669456434011230869999936549781342762367629171888236194263473893246099722 (-37018946263610413023/10000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3139311041458476410825043830940327080464346246673063061715293765341252725230881390806010394345167039475833821122818410180159775453006573382081350985833863783182708752564088665565042205860182640861228715263118085406958247587387935086382363464351874 (-74068719064570437/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3104573134674722102391818493427598804591544128088356158918892980615854853148417756999232831172532591008556822199588008110781129975451894749646562460688738569836043787164899201025805695802915401313275883800529902585209707108110897480678031946543233 (-364935997430609211273/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1723752449036715330602488621737094829474725756903362417592089483988222605709842425258118965180731403201564470355024910011211497263246483387547463614851610163603402323469354772601628689168562890444913087828856581246129329415424279759038408829583625 (-462211696123580080341/125000000000000000000:ℚ) true))))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay433_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤98) (j : Fin n) :
    Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay433_supportThrough32 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough64 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough96 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough98 : ∀ j : Fin 2,((localReplay433_model.core.support (localReplay433_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 2,((localReplay433_model.core.support (localReplay433_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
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
  by_cases h98 : j.val<98
  · let offset : Fin 2 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay433_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay433_supportThrough98 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed337Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed337Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (337:Fin 409)).1 (representativePattern (337:Fin 409)).2) : False := by
  rw [show representativePattern (337:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed337Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (153/50:ℝ) ≤ p) (hb : p ≤ (77/25:ℝ)) (j : Fin 4)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![329,332,333,337] : Fin 4 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (307/100 : ℝ) with hi0 | lo0
    · exact ProjectionCase329.exclude300Mixed329Ordinary153d50To307d100Projection ha hi0 ordinary P state.negative chart
    exact ProjectionCase329.exclude300Mixed329Ordinary307d100To77d25Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (307/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed332Ordinary153d50To307d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed332Ordinary307d100To77d25Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (307/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed333Ordinary153d50To307d100Projection ha hi0 ordinary P state.negative chart
    exact ProjectionCase333.exclude300Mixed333Ordinary307d100To77d25Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (307/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed337Ordinary153d50To307d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed337Ordinary307d100To77d25Projection lo0.le hb ordinary P state.negative chart

#print axioms solution
