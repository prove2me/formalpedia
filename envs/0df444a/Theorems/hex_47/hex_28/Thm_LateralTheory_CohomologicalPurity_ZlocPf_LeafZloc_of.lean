-- Prove2me | Theorems.hex_47.hex_28.Thm_LateralTheory_CohomologicalPurity_ZlocPf_LeafZloc_of
-- name    : LateralTheory.CohomologicalPurity.ZlocPf.LeafZloc_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:25.782421+00:00
-- url     : https://prove2.me/theorems/47289659-436d-5b1c-83b9-323a3aada306
-- title:
--   Zloc Pf: Leaf Zloc of
-- statement:
--   The Zloc Pf construction uses the Leaf Zloc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L78-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L78-L113

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6d.hex_06.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZlocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZlocPf
open LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.ZlocPf.LeafZloc_of : LateralTheory.CohomologicalPurity.Cl.Flq.LeafZloc := by sorry
