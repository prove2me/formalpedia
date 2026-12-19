-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate.prefix_241
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T12:27:27.241057+00:00
-- url     : https://prove2.me/submissions/f5f93561-3e71-4777-a11f-2333abcd138f

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_6f.hex_e7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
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
import Theorems.hex_09.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_prefix_221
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_222 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 222) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P)] := by
  have hs : (skeleton B P).take 222 = (skeleton B P).take 221 ++
      [(skeleton B P).getD 221 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_221 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_223 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 223) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P)] := by
  have hs : (skeleton B P).take 223 = (skeleton B P).take 222 ++
      [(skeleton B P).getD 222 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_222 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_224 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 224) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P)] := by
  have hs : (skeleton B P).take 224 = (skeleton B P).take 223 ++
      [(skeleton B P).getD 223 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_223 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_225 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 225) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P)] := by
  have hs : (skeleton B P).take 225 = (skeleton B P).take 224 ++
      [(skeleton B P).getD 224 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_224 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_226 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 226) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P)] := by
  have hs : (skeleton B P).take 226 = (skeleton B P).take 225 ++
      [(skeleton B P).getD 225 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_225 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_227 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 227) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P)] := by
  have hs : (skeleton B P).take 227 = (skeleton B P).take 226 ++
      [(skeleton B P).getD 226 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_226 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_228 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 228) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P)] := by
  have hs : (skeleton B P).take 228 = (skeleton B P).take 227 ++
      [(skeleton B P).getD 227 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_227 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_229 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 229) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P)] := by
  have hs : (skeleton B P).take 229 = (skeleton B P).take 228 ++
      [(skeleton B P).getD 228 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_228 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_230 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 230) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P)] := by
  have hs : (skeleton B P).take 230 = (skeleton B P).take 229 ++
      [(skeleton B P).getD 229 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_229 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_231 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 231) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P)] := by
  have hs : (skeleton B P).take 231 = (skeleton B P).take 230 ++
      [(skeleton B P).getD 230 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_230 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_232 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 232) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P)] := by
  have hs : (skeleton B P).take 232 = (skeleton B P).take 231 ++
      [(skeleton B P).getD 231 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_231 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_233 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 233) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P)] := by
  have hs : (skeleton B P).take 233 = (skeleton B P).take 232 ++
      [(skeleton B P).getD 232 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_232 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_234 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 234) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P)] := by
  have hs : (skeleton B P).take 234 = (skeleton B P).take 233 ++
      [(skeleton B P).getD 233 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_233 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_235 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 235) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P)] := by
  have hs : (skeleton B P).take 235 = (skeleton B P).take 234 ++
      [(skeleton B P).getD 234 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_234 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_236 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 236) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P), (v235 B P)] := by
  have hs : (skeleton B P).take 236 = (skeleton B P).take 235 ++
      [(skeleton B P).getD 235 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_235 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_237 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 237) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P), (v235 B P), (v236 B P)] := by
  have hs : (skeleton B P).take 237 = (skeleton B P).take 236 ++
      [(skeleton B P).getD 236 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_236 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_238 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 238) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P), (v235 B P), (v236 B P), (v237 B P)] := by
  have hs : (skeleton B P).take 238 = (skeleton B P).take 237 ++
      [(skeleton B P).getD 237 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_237 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_239 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 239) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P), (v235 B P), (v236 B P), (v237 B P), (v238 B P)] := by
  have hs : (skeleton B P).take 239 = (skeleton B P).take 238 ++
      [(skeleton B P).getD 238 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_238 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_240 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 240) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P), (v235 B P), (v236 B P), (v237 B P), (v238 B P), (v239 B P)] := by
  have hs : (skeleton B P).take 240 = (skeleton B P).take 239 ++
      [(skeleton B P).getD 239 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_239 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 241) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P), (v235 B P), (v236 B P), (v237 B P), (v238 B P), (v239 B P), (v240 B P)] := by
  have hs : (skeleton B P).take 241 = (skeleton B P).take 240 ++
      [(skeleton B P).getD 240 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_240 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
