-- Prove2me | Theorems.hex_21.hex_f1.Thm_LownerHeinzCore_OperatorConcaveAll_operatorConcave
-- name    : LownerHeinzCore.OperatorConcaveAll.operatorConcave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:24.242152+00:00
-- url     : https://prove2.me/theorems/21f123ef-9a30-5944-b34a-05c1bb56fe8c
-- title:
--   Operator Concave All: operator Concave
-- statement:
--   Specialize `OperatorConcaveAll` to a single ambient algebra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L437-L440
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L437-L440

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

theorem LownerHeinzCore.OperatorConcaveAll.operatorConcave {f : ℝ → ℝ} (h : OperatorConcaveAll.{u} f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorConcave (𝓐 := 𝓑) f := by sorry
