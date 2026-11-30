-- Prove2me | Theorems.hex_35.hex_f0.Thm_GlobalTheory_T_flat_extension_regular_sequence
-- name    : GlobalTheory.T.flat_extension_regular_sequence
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:21:23.404121+00:00
-- url     : https://prove2.me/theorems/35f0f05e-725a-5c42-9382-9c4477c32224
-- title:
--   T: flat extension regular sequence
-- statement:
--   The T construction uses the flat extension regular sequence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatExtensionRegularSequenceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatExtensionRegularSequenceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatExtensionRegularSequence
import Mathlib
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatExtensionRegularSequenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm.R.FinalTheorems
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_extension_regular_sequence : ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] (φ : A →+* B) [IsLocalHom φ], φ.Flat → IsRegularLocalRing (B ⧸ (IsLocalRing.maximalIdeal A).map φ) → ∀ (n : ℕ) (r : Fin n → A), Rsp A n r → ∃ (g : ℕ) (s : Fin g → B), Rsp B (n + g) (Fin.append (fun i => φ (r i)) s) := by sorry
