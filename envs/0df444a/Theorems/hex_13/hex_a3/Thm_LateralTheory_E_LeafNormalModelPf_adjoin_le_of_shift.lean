-- Prove2me | Theorems.hex_13.hex_a3.Thm_LateralTheory_E_LeafNormalModelPf_adjoin_le_of_shift
-- name    : LateralTheory.E.LeafNormalModelPf.adjoin_le_of_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:48.256124+00:00
-- url     : https://prove2.me/theorems/13a39159-65ec-57c7-8ab1-77fb824cf45a
-- title:
--   Leaf Normal Model Pf: adjoin le of shift
-- statement:
--   The Leaf Normal Model Pf construction uses the adjoin le of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L72-L87

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafNormalModelPf

theorem LateralTheory.E.LeafNormalModelPf.adjoin_le_of_shift {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {u : L} (hu : u ≠ 0)
    (h : ∀ x ∈ intCl Ω u, ∃ n : ℕ, x * u⁻¹ ^ n ∈ intCl Ω u⁻¹) :
    Algebra.adjoin Ω ((intCl Ω u : Set L) ∪ {u⁻¹}) ≤ Algebra.adjoin Ω ((intCl Ω u⁻¹ : Set L) ∪ {u}) := by sorry
