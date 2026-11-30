-- Prove2me | Theorems.hex_22.hex_fd.Thm_GlobalTheory_lattice_mod_reps_card_le
-- name    : GlobalTheory.lattice_mod_reps_card_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:32:33.080715+00:00
-- url     : https://prove2.me/theorems/22fd6986-d1b5-4d19-929e-f40d6848f53c
-- title:
--   Global Theory: lattice mod reps card le
-- statement:
--   The Global Theory construction uses the lattice mod reps card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModRepsCardLe.lean#L7-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModRepsCardLe.lean#L7-L61

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_22.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModRepsCardLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory

theorem GlobalTheory.lattice_mod_reps_card_le : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r M : ℕ)
    (Λ : Submodule (𝓞 E) (Fin r → E)), 1 ≤ M → Λ.FG → ∃ T : Finset (Fin r → E),
    T.card ≤ M ^ (2 * fdeg E * r) ∧ (∀ t ∈ T, t ∈ Λ) ∧ ∀ x ∈ Λ, ∃ t ∈ T, ∃ y ∈ Λ, x = t + M • y := by sorry
