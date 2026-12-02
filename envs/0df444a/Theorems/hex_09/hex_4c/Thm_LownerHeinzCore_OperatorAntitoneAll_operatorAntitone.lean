-- Prove2me | Theorems.hex_09.hex_4c.Thm_LownerHeinzCore_OperatorAntitoneAll_operatorAntitone
-- name    : LownerHeinzCore.OperatorAntitoneAll.operatorAntitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:08.098197+00:00
-- url     : https://prove2.me/theorems/094c3631-0c3c-5480-8bb5-0b8fc419c702
-- title:
--   Operator Antitone All: operator Antitone
-- statement:
--   Specialize `OperatorAntitoneAll` to a single ambient algebra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L407-L410
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L407-L410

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

theorem LownerHeinzCore.OperatorAntitoneAll.operatorAntitone {f : ℝ → ℝ} (h : OperatorAntitoneAll.{u} f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorAntitone (𝓐 := 𝓑) f := by sorry
