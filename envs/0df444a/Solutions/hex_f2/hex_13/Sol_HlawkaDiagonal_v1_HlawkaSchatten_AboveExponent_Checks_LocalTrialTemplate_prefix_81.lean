-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate.prefix_81
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T12:18:25.831746+00:00
-- url     : https://prove2.me/submissions/bb5e0564-3925-4409-8fdc-c37601c23990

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
import Theorems.hex_74.hex_a6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_prefix_61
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
private theorem prefix_62 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 62) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P)] := by
  have hs : (skeleton B P).take 62 = (skeleton B P).take 61 ++
      [(skeleton B P).getD 61 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_61 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_63 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 63) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P)] := by
  have hs : (skeleton B P).take 63 = (skeleton B P).take 62 ++
      [(skeleton B P).getD 62 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_62 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_64 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 64) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P)] := by
  have hs : (skeleton B P).take 64 = (skeleton B P).take 63 ++
      [(skeleton B P).getD 63 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_63 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_65 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 65) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P)] := by
  have hs : (skeleton B P).take 65 = (skeleton B P).take 64 ++
      [(skeleton B P).getD 64 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_64 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_66 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 66) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P)] := by
  have hs : (skeleton B P).take 66 = (skeleton B P).take 65 ++
      [(skeleton B P).getD 65 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_65 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_67 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 67) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P)] := by
  have hs : (skeleton B P).take 67 = (skeleton B P).take 66 ++
      [(skeleton B P).getD 66 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_66 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_68 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 68) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P)] := by
  have hs : (skeleton B P).take 68 = (skeleton B P).take 67 ++
      [(skeleton B P).getD 67 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_67 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_69 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 69) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P)] := by
  have hs : (skeleton B P).take 69 = (skeleton B P).take 68 ++
      [(skeleton B P).getD 68 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_68 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_70 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 70) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P)] := by
  have hs : (skeleton B P).take 70 = (skeleton B P).take 69 ++
      [(skeleton B P).getD 69 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_69 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_71 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 71) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P)] := by
  have hs : (skeleton B P).take 71 = (skeleton B P).take 70 ++
      [(skeleton B P).getD 70 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_70 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_72 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 72) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P)] := by
  have hs : (skeleton B P).take 72 = (skeleton B P).take 71 ++
      [(skeleton B P).getD 71 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_71 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_73 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 73) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P)] := by
  have hs : (skeleton B P).take 73 = (skeleton B P).take 72 ++
      [(skeleton B P).getD 72 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_72 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_74 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 74) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P)] := by
  have hs : (skeleton B P).take 74 = (skeleton B P).take 73 ++
      [(skeleton B P).getD 73 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_73 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_75 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 75) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P)] := by
  have hs : (skeleton B P).take 75 = (skeleton B P).take 74 ++
      [(skeleton B P).getD 74 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_74 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_76 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 76) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P)] := by
  have hs : (skeleton B P).take 76 = (skeleton B P).take 75 ++
      [(skeleton B P).getD 75 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_75 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_77 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 77) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P)] := by
  have hs : (skeleton B P).take 77 = (skeleton B P).take 76 ++
      [(skeleton B P).getD 76 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_76 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_78 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 78) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P)] := by
  have hs : (skeleton B P).take 78 = (skeleton B P).take 77 ++
      [(skeleton B P).getD 77 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_77 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_79 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 79) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P)] := by
  have hs : (skeleton B P).take 79 = (skeleton B P).take 78 ++
      [(skeleton B P).getD 78 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_78 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_80 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 80) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P)] := by
  have hs : (skeleton B P).take 80 = (skeleton B P).take 79 ++
      [(skeleton B P).getD 79 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_79 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 81) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P)] := by
  have hs : (skeleton B P).take 81 = (skeleton B P).take 80 ++
      [(skeleton B P).getD 80 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_80 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
