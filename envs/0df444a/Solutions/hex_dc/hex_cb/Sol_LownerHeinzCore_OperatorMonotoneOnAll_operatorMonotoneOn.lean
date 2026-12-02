-- Prove2me | solution 1 for LownerHeinzCore.OperatorMonotoneOnAll.operatorMonotoneOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:54.53671+00:00
-- url     : https://prove2.me/submissions/155ef602-73ce-4a76-aaef-f226aeaea734

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit 𝓐 [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐]
namespace LownerHeinzCore
namespace OperatorMonotoneOnAll
theorem _root_.solution {s : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorMonotoneOnAll.{u} s f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorMonotoneOn (𝓐 := 𝓑) s f := h
end OperatorMonotoneOnAll
end LownerHeinzCore
