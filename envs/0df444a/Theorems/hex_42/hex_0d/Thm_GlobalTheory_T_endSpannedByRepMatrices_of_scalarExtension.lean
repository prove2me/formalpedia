-- Prove2me | Theorems.hex_42.hex_0d.Thm_GlobalTheory_T_endSpannedByRepMatrices_of_scalarExtension
-- name    : GlobalTheory.T.endSpannedByRepMatrices_of_scalarExtension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:10:52.921278+00:00
-- url     : https://prove2.me/theorems/420d89ad-c236-5c91-88aa-1634f4f188f7
-- title:
--   T: end Spanned By Rep Matrices of scalar Extension
-- statement:
--   The T construction uses the end Spanned By Rep Matrices of scalar Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedByRepMatricesOfScalarExtensionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedByRepMatricesOfScalarExtensionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedByRepMatricesOfScalarExtension
import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedByRepMatricesOfScalarExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.endSpannedByRepMatrices_of_scalarExtension : ∀ {Γ L E : Type} [Group Γ] [Field L] [Field E] (f : L →+* E) {a : ℕ} (τ : Γ →* GL (Fin a) L) (U : Submodule L (Fin a → L)), EndSpanned (mapRep f τ) (Submodule.span E ((fun v => f ∘ v) '' (U : Set (Fin a → L)))) → EndSpanned τ U := by sorry
