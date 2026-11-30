-- Prove2me | Theorems.hex_01.hex_5a.Thm_GlobalTheory_T_fromSpec_comap_eq_bot_eq_genericPoint
-- name    : GlobalTheory.T.fromSpec_comap_eq_bot_eq_genericPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:24:32.068276+00:00
-- url     : https://prove2.me/theorems/015a7391-ae5f-52c8-9132-888f5374c6b9
-- title:
--   T: from Spec comap eq bot eq generic Point
-- statement:
--   The T construction uses the from Spec comap eq bot eq generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromSpecComapEqBotEqGenericPointStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromSpecComapEqBotEqGenericPointStatement.lean#L7-L8

import Mathlib
import Definitions.hex_44.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecComapEqBotEqGenericPoint
import Mathlib
import Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecComapEqBotEqGenericPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fromSpec_comap_eq_bot_eq_genericPoint : ∀ (X Y : Scheme.{0}) [IsIntegral X] (π : Y ⟶ X) (V : X.Opens), IsAffineOpen V → ∀ (hW : IsAffineOpen (π ⁻¹ᵁ V)) (P : Ideal Γ(Y, π ⁻¹ᵁ V)) (hP : P.IsPrime), P.comap (π.app V).hom = ⊥ → π (hW.fromSpec ⟨P, hP⟩) = genericPoint X := by sorry
