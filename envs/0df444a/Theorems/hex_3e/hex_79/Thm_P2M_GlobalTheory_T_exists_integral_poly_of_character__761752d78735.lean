-- Prove2me | Theorems.hex_3e.hex_79.Thm_P2M_GlobalTheory_T_exists_integral_poly_of_character__761752d78735
-- name    : P2M_GlobalTheory_T_exists_integral_poly_of_character__761752d78735
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:39:25.468123+00:00
-- url     : https://prove2.me/theorems/3e794f5c-1c83-4617-81b4-8cdf466becf4
-- title:
--   P2 M Global Theory T exists integral poly of character  761752d78735: P2 M Global Theory T exists integral poly of character  761752d78735
-- statement:
--   The P2 M Global Theory T exists integral poly of character  761752d78735 construction uses the P2 M Global Theory T exists integral poly of character  761752d78735 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralPolyOfCharacterStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralPolyOfCharacterStatement.lean#L6-L7

import Mathlib
import Definitions.hex_22.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolyOfCharacter
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_9d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolyOfCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_integral_poly_of_character__761752d78735 : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (G : Type) [AddCommGroup G] [Fintype G] (x χ : G → K), Function.Injective x → (∀ i j, χ (i + j) = χ i * χ j) → (∀ k : Fin (Fintype.card G), ∃ c : Fin (Fintype.card G) → Fin (Fintype.card G) → K, (∀ a b, ‖c a b‖ ≤ 1) ∧ ∀ i j, x (i + j) ^ (k : ℕ) = ∑ a, ∑ b, c a b * x i ^ (a : ℕ) * x j ^ (b : ℕ)) → ∃ g : Polynomial K, (∀ k, ‖g.coeff k‖ ≤ 1) ∧ ∀ i, g.eval (x i) = χ i := by sorry

alias «GlobalTheory».«T».«exists_integral_poly_of_character'» := P2M_GlobalTheory_T_exists_integral_poly_of_character__761752d78735
