-- Prove2me | Theorems.hex_32.hex_6c.Thm_LateralTheory_E_UnitSections_LeafUnitSec_of
-- name    : LateralTheory.E.UnitSections.LeafUnitSec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:07:48.956509+00:00
-- url     : https://prove2.me/theorems/326c9739-e391-53db-94b6-88a3da4e8aa6
-- title:
--   Unit Sections: Leaf Unit Sec of
-- statement:
--   The Unit Sections construction uses the Leaf Unit Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitSections.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitSections.lean#L25-L26

import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Definitions.hex_35.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_UnitSections
import Theorems.hex_50.hex_fa.Thm_LateralTheory_E_LeafUnitSecPf_Indep_LeafUnitSec_of
import Theorems.hex_c0.hex_f5.Thm_LateralTheory_E_LeafUnitSecPf_LeafUnitSec_of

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
open LateralTheory LateralTheory.E LateralTheory.E.UnitSections

theorem LateralTheory.E.UnitSections.LeafUnitSec_of : LateralTheory.E.LeafOneExistsPf.LeafUnitSec := by sorry
