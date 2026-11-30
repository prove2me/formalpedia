-- Prove2me | Theorems.hex_34.hex_25.Thm_LateralTheory_CohomologicalPurity_PurPf_purT_bij
-- name    : LateralTheory.CohomologicalPurity.PurPf.purT_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:46.075584+00:00
-- url     : https://prove2.me/theorems/34250b65-efdd-5f1b-8896-88f685a04864
-- title:
--   Pur Pf: pur T bij
-- statement:
--   The Pur Pf construction uses the pur T bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurPf.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurPf.lean#L36-L43

import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurPf

theorem LateralTheory.CohomologicalPurity.PurPf.purT_bij {d : ℕ} (T : ∀ P : SP d, Tube P) (q : ℕ) [NeZero q] (P : SP d) (hq : IsUnit (q : Γ(P.X, ⊤)))
    (n i : ℤ) : Function.Bijective (purT T q P n i) := by sorry
