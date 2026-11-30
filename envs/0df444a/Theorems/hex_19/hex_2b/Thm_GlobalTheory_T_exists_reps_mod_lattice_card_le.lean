-- Prove2me | Theorems.hex_19.hex_2b.Thm_GlobalTheory_T_exists_reps_mod_lattice_card_le
-- name    : GlobalTheory.T.exists_reps_mod_lattice_card_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:26:16.337831+00:00
-- url     : https://prove2.me/theorems/192bed25-b5ce-4cdc-8268-e4c2b9ffc8ad
-- title:
--   T: exists reps mod lattice card le
-- statement:
--   The T construction uses the exists reps mod lattice card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModRepsCardLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModRepsCardLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_22.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModRepsCardLe
import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_39.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModRepsCardLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_reps_mod_lattice_card_le : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r M : ℕ) (Λ : Submodule (𝓞 E) (Fin r → E)), 1 ≤ M → Λ.FG → ∃ T : Finset (Fin r → E), T.card ≤ M ^ (2 * fdeg E * r) ∧ (∀ t ∈ T, t ∈ Λ) ∧ ∀ x ∈ Λ, ∃ t ∈ T, ∃ y ∈ Λ, x = t + M • y := by sorry
