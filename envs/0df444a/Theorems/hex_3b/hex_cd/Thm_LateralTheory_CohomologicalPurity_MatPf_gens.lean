-- Prove2me | Theorems.hex_3b.hex_cd.Thm_LateralTheory_CohomologicalPurity_MatPf_gens
-- name    : LateralTheory.CohomologicalPurity.MatPf.gens
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:38.527363+00:00
-- url     : https://prove2.me/theorems/3bcde3c4-e3b3-5130-8682-49d7ef5a8024
-- title:
--   Mat Pf: gens
-- statement:
--   The Mat Pf construction uses the gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMatPf.lean#L8-L14

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_25.hex_9c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.MatPf

theorem LateralTheory.CohomologicalPurity.MatPf.gens {d : ℕ} {A : Type} [CommRing A] (x y : Fin d → A)
    (h : Ideal.span (Set.range x) ≤ Ideal.span (Set.range y)) :
    ∃ N : Matrix (Fin d) (Fin d) A, x = N *ᵥ y := by sorry
