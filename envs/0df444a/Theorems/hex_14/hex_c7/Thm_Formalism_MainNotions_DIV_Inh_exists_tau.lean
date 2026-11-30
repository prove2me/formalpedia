-- Prove2me | Theorems.hex_14.hex_c7.Thm_Formalism_MainNotions_DIV_Inh_exists_tau
-- name    : Formalism.MainNotions.DIV.Inh.exists_tau
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:18:42.212133+00:00
-- url     : https://prove2.me/theorems/14c76374-4d14-5d00-83b7-10ed811b407a
-- title:
--   Inh: exists tau
-- statement:
--   The Inh construction uses the exists tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L52-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L52-L104

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.exists_tau (p : ℕ) {C : Type} [NormedField C] {Y : Type} [AddCommGroup Y] [Module.Finite ℤ Y]
    (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (h : ∀ a b, ∃ u : Cˣ, β a b = BoundaryLocalData.vU p u) :
    ∃ t : Y → Y → Cˣ, (∀ a a' b, t (a + a') b = t a b * t a' b) ∧ (∀ a b b', t a (b + b') = t a b * t a b') ∧
      (∀ a b a' b', β a b = β a' b' → t a b = t a' b') ∧ ∀ a b, β a b = BoundaryLocalData.vU p (t a b) := by sorry
