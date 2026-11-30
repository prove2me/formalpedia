-- Prove2me | Theorems.hex_2d.hex_26.Thm_LateralTheory_E_GlueRelPfCone_GlueRel_of
-- name    : LateralTheory.E.GlueRelPfCone.GlueRel_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:45.03817+00:00
-- url     : https://prove2.me/theorems/2d2639bc-0bbd-589d-80aa-4b4415277353
-- title:
--   Glue Rel Pf Cone: Glue Rel of
-- statement:
--   The Glue Rel Pf Cone construction uses the Glue Rel of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L48-L49

import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf
import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
import Theorems.hex_3c.hex_34.Thm_LateralTheory_E_GlueRelPf_GlueRel_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.GlueRelPfCone

theorem LateralTheory.E.GlueRelPfCone.GlueRel_of (hE : LateralTheory.E.GlueRelPf.EdgeInj) : LateralTheory.E.LocGlueEtPf.GlueRel := by sorry
