-- Prove2me | Theorems.hex_34.hex_b5.Thm_GlobalTheory_T_embedsInRegularRepresentationCopies_of_characterTwist
-- name    : GlobalTheory.T.embedsInRegularRepresentationCopies_of_characterTwist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:23:06.774209+00:00
-- url     : https://prove2.me/theorems/34b53a84-9fd9-59b4-bcd2-32e4c0c88782
-- title:
--   T: embeds In Regular Representation Copies of character Twist
-- statement:
--   The T construction uses the embeds In Regular Representation Copies of character Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbedsInRegularRepresentationCopiesOfCharacterTwStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbedsInRegularRepresentationCopiesOfCharacterTwStatement.lean#L6-L7

import Mathlib
import Definitions.hex_de.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfCharacterTw
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_d5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfCharacterTwStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.embedsInRegularRepresentationCopies_of_characterTwist : ∀ (K Γ V : Type) [Field K] [Group Γ] [AddCommGroup V] [Module K V] (ρ ρ' : Representation K Γ V) (χ : Γ →* Kˣ), (∀ g v, ρ' g v = ((χ g : Kˣ) : K) • ρ g v) → ∀ (H : Subgroup Γ) (n : ℕ), EmbReg ρ H n → EmbReg ρ' H n := by sorry
