-- Prove2me | Theorems.hex_2b.hex_7f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_original_middle_trial_close
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.original_middle_trial_close
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T02:25:54.613349+00:00
-- url     : https://prove2.me/theorems/2b7ff40b-37e0-56db-af56-cf139809412f
-- title:
--   original_middle_trial_close
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.original_middle_trial_close. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/DirectMiddleTrialClose.lean; Git blob c338f1c917bd880c57989913985737fef751bca0; source SHA-256 f8ddaac142c5855cc638977faa693ab8a3113f274f94c659f9ab4f72e3dc15fb; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_50.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectAllocation
import Definitions.hex_06.hex_5d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientFrame
import Definitions.hex_7e.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientMathematics
import Definitions.hex_bd.hex_d6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleFrameV3
import Definitions.hex_01.hex_11.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleMathematicsV3
import Definitions.hex_b7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddlePaymentsV3
import Definitions.hex_e7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleTemplate
import Definitions.hex_7a.hex_dc.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectUniformCurvature
import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_4c.hex_28.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointMathematicsV3
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Definitions.hex_55.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
import Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_8a.hex_4a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SmallPairUnitPhysical
import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_f9.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_graphCheck_sound
import Theorems.hex_8c.hex_e8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_original_direct_trial_close
import Theorems.hex_d5.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_endpoint_values_enclosed
import Theorems.hex_fb.hex_17.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_eval_skeleton
import Theorems.hex_aa.hex_5a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_all_endpoint_guards_sound
import Theorems.hex_77.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_normalized_model
import Theorems.hex_25.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_GraphWitnessErasure_templateCheck_sound
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
import Theorems.hex_f2.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_32
import Theorems.hex_de.hex_44.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_46
import Theorems.hex_49.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_endpointR_eq_largePairR
import Theorems.hex_58.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_endpointValue_eq_largePairK1
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_48.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_pair_length

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.original_middle_trial_close {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hfull : endpointTemplateCheck nodes thetaQ Dq = true)
    (hdirect : DirectCoefficientTemplate.directTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hscalar2 : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ DirectCoefficientTemplate.lo (DirectCoefficientTemplate.actualBounds nodes) 0)
    (hbracket : (⟨40,120⟩ : NamedGuard) ∈ guards) (hsmall : (⟨13,789⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,925⟩ : NamedGuard) ∈ guards) (hG : (⟨20,856⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp3 : 3 ≤ p) (hp34 : p ≤ (17/5 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    (hpC : criticalExponent < p) (hcost : cyclicCostPerInput p mu tau = 0)
    (hslope : cyclicCostSlope p mu tau = 0) : mu ≤ sharpReciprocal p := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
