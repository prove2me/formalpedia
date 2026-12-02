-- Prove2me | Theorems.hex_3c.hex_e0.Thm_LownerHeinzCore_operatorConcaveOn_iff_operatorConvexOn_neg
-- name    : LownerHeinzCore.operatorConcaveOn_iff_operatorConvexOn_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:08.31405+00:00
-- url     : https://prove2.me/theorems/3ce0b82a-3ec1-5ebd-887e-1054ba0e3913
-- title:
--   Lowner Heinz Core: operator Concave On iff operator Convex On neg
-- statement:
--   `OperatorConcaveOn` is, by definition, `OperatorConvexOn` of the negated function.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L335-L337
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L335-L337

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
omit [StarOrderedRing 𝓐] [Nontrivial 𝓐]

theorem LownerHeinzCore.operatorConcaveOn_iff_operatorConvexOn_neg (s : Set ℝ) (f : ℝ → ℝ) :
    OperatorConcaveOn (𝓐 := 𝓐) s f ↔ OperatorConvexOn (𝓐 := 𝓐) s (fun x ↦ -f x) := by sorry
