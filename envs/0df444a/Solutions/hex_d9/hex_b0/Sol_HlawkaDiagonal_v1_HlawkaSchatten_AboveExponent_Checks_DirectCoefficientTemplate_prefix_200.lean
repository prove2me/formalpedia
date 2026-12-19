-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.prefix_200
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:56:27.54689+00:00
-- url     : https://prove2.me/submissions/097567a3-5774-40d8-a0b7-0d92d0598b86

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
import Theorems.hex_23.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_prefix_180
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
private theorem prefix_181 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 181) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 181 = (skeleton B thetaQ).take 180 ++
      [(skeleton B thetaQ).getD 180 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_180 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_182 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 182) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 182 = (skeleton B thetaQ).take 181 ++
      [(skeleton B thetaQ).getD 181 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_181 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_183 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 183) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 183 = (skeleton B thetaQ).take 182 ++
      [(skeleton B thetaQ).getD 182 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_182 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_184 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 184) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 184 = (skeleton B thetaQ).take 183 ++
      [(skeleton B thetaQ).getD 183 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_183 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_185 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 185) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 185 = (skeleton B thetaQ).take 184 ++
      [(skeleton B thetaQ).getD 184 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_184 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_186 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 186) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 186 = (skeleton B thetaQ).take 185 ++
      [(skeleton B thetaQ).getD 185 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_185 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_187 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 187) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 187 = (skeleton B thetaQ).take 186 ++
      [(skeleton B thetaQ).getD 186 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_186 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_188 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 188) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 188 = (skeleton B thetaQ).take 187 ++
      [(skeleton B thetaQ).getD 187 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_187 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_189 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 189) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 189 = (skeleton B thetaQ).take 188 ++
      [(skeleton B thetaQ).getD 188 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_188 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_190 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 190) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 190 = (skeleton B thetaQ).take 189 ++
      [(skeleton B thetaQ).getD 189 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_189 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_191 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 191) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 191 = (skeleton B thetaQ).take 190 ++
      [(skeleton B thetaQ).getD 190 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_190 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_192 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 192) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 192 = (skeleton B thetaQ).take 191 ++
      [(skeleton B thetaQ).getD 191 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_191 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_193 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 193) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 193 = (skeleton B thetaQ).take 192 ++
      [(skeleton B thetaQ).getD 192 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_192 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_194 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 194) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 194 = (skeleton B thetaQ).take 193 ++
      [(skeleton B thetaQ).getD 193 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_193 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_195 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 195) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 195 = (skeleton B thetaQ).take 194 ++
      [(skeleton B thetaQ).getD 194 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_194 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_196 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 196) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 196 = (skeleton B thetaQ).take 195 ++
      [(skeleton B thetaQ).getD 195 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_195 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_197 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 197) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 197 = (skeleton B thetaQ).take 196 ++
      [(skeleton B thetaQ).getD 196 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_196 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_198 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 198) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu), (v197 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 198 = (skeleton B thetaQ).take 197 ++
      [(skeleton B thetaQ).getD 197 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_197 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_199 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 199) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu), (v197 B thetaQ p tau mu), (v198 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 199 = (skeleton B thetaQ).take 198 ++
      [(skeleton B thetaQ).getD 198 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_198 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 200) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu), (v197 B thetaQ p tau mu), (v198 B thetaQ p tau mu), (v199 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 200 = (skeleton B thetaQ).take 199 ++
      [(skeleton B thetaQ).getD 199 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_199 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
