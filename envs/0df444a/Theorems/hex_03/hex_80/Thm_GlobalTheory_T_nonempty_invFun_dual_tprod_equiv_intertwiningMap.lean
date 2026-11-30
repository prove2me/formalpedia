-- Prove2me | Theorems.hex_03.hex_80.Thm_GlobalTheory_T_nonempty_invFun_dual_tprod_equiv_intertwiningMap
-- name    : GlobalTheory.T.nonempty_invFun_dual_tprod_equiv_intertwiningMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:38:40.821053+00:00
-- url     : https://prove2.me/theorems/0380374c-5d67-5523-b857-1cb5d976d07f
-- title:
--   T: nonempty inv Fun dual tprod equiv intertwining Map
-- statement:
--   The T construction uses the nonempty inv Fun dual tprod equiv intertwining Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunDualTprodEquivStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunDualTprodEquivStatement.lean#L7-L8

import Mathlib
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunDualTprodEquiv
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_a5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunDualTprodEquivStatement
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_invFun_dual_tprod_equiv_intertwiningMap : ∀ (G V W : Type) [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (σ : Representation ℂ G W), Nonempty (invFun (ρ.dual.tprod σ) ≃ₗ[ℂ] σ.IntertwiningMap ρ) := by sorry
