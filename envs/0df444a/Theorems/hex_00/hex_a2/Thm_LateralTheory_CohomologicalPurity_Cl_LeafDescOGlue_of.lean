-- Prove2me | Theorems.hex_00.hex_a2.Thm_LateralTheory_CohomologicalPurity_Cl_LeafDescOGlue_of
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafDescOGlue_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:59.914465+00:00
-- url     : https://prove2.me/theorems/00a263d0-3e43-5176-a984-51a4aeec83fb
-- title:
--   Cl: Leaf Desc OGlue of
-- statement:
--   The Cl construction uses the Leaf Desc OGlue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescOGluePfP.lean#L132-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescOGluePfP.lean#L132-L132

import Definitions.hex_6c.hex_33.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPfGlue
import Definitions.hex_1e.hex_7e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOGluePfP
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.LeafDescOGlue_of : LeafDescOGlue := by sorry
