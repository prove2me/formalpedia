-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.prefix_140
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:53:17.917406+00:00
-- url     : https://prove2.me/submissions/7682fea7-f1d7-4c32-8ece-86eb28b69c1c

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_c0.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_prefix_121
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_121 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 121) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ []) := by
  simpa only [show (skeleton B thetaQ).take 121 = (ProjectedCoefficientTemplate.skeleton (prefixBounds B) thetaQ).take 121 from rfl, List.append_nil, ProjectedCoefficientTemplate.values, List.take_succ_cons, List.take_zero] using
    ProjectedCoefficientTemplate.prefix_121 (prefixBounds B) thetaQ p tau mu
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_122 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 122) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 122 = (skeleton B thetaQ).take 121 ++
      [(skeleton B thetaQ).getD 121 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_121 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_123 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 123) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 123 = (skeleton B thetaQ).take 122 ++
      [(skeleton B thetaQ).getD 122 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_122 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_124 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 124) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 124 = (skeleton B thetaQ).take 123 ++
      [(skeleton B thetaQ).getD 123 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_123 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_125 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 125) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 125 = (skeleton B thetaQ).take 124 ++
      [(skeleton B thetaQ).getD 124 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_124 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_126 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 126) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 126 = (skeleton B thetaQ).take 125 ++
      [(skeleton B thetaQ).getD 125 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_125 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_127 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 127) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 127 = (skeleton B thetaQ).take 126 ++
      [(skeleton B thetaQ).getD 126 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_126 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_128 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 128) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 128 = (skeleton B thetaQ).take 127 ++
      [(skeleton B thetaQ).getD 127 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_127 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_129 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 129) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 129 = (skeleton B thetaQ).take 128 ++
      [(skeleton B thetaQ).getD 128 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_128 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_130 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 130) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 130 = (skeleton B thetaQ).take 129 ++
      [(skeleton B thetaQ).getD 129 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_129 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_131 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 131) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 131 = (skeleton B thetaQ).take 130 ++
      [(skeleton B thetaQ).getD 130 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_130 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_132 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 132) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 132 = (skeleton B thetaQ).take 131 ++
      [(skeleton B thetaQ).getD 131 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_131 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_133 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 133) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 133 = (skeleton B thetaQ).take 132 ++
      [(skeleton B thetaQ).getD 132 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_132 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_134 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 134) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 134 = (skeleton B thetaQ).take 133 ++
      [(skeleton B thetaQ).getD 133 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_133 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_135 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 135) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 135 = (skeleton B thetaQ).take 134 ++
      [(skeleton B thetaQ).getD 134 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_134 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_136 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 136) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 136 = (skeleton B thetaQ).take 135 ++
      [(skeleton B thetaQ).getD 135 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_135 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_137 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 137) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 137 = (skeleton B thetaQ).take 136 ++
      [(skeleton B thetaQ).getD 136 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_136 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_138 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 138) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 138 = (skeleton B thetaQ).take 137 ++
      [(skeleton B thetaQ).getD 137 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_137 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_139 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 139) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 139 = (skeleton B thetaQ).take 138 ++
      [(skeleton B thetaQ).getD 138 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_138 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 140) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 140 = (skeleton B thetaQ).take 139 ++
      [(skeleton B thetaQ).getD 139 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_139 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
