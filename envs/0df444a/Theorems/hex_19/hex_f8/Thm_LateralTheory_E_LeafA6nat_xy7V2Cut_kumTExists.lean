-- Prove2me | Theorems.hex_19.hex_f8.Thm_LateralTheory_E_LeafA6nat_xy7V2Cut_kumTExists
-- name    : LateralTheory.E.LeafA6nat_xy7V2Cut.kumTExists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:30:13.033496+00:00
-- url     : https://prove2.me/theorems/19f8fec5-a4ec-5125-aec3-e74c9e25df22
-- title:
--   Leaf A6nat xy7 V2 Cut: kum TExists
-- statement:
--   The Leaf A6nat xy7 V2 Cut construction uses the kum TExists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleFirstChernClassRepresentedByChernCocycle.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleFirstChernClassRepresentedByChernCocycle.lean#L24-L25

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_f1.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_TwPairExists
import Definitions.hex_63.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatCupPf
import Definitions.hex_65.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatOnePf
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
import Definitions.hex_35.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_UnitSections
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_db.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LeafEvMkPf
import Definitions.hex_5f.hex_07.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassValueFirst
import Definitions.hex_0b.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassValueSecond
import Definitions.hex_31.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleFirst
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
import Definitions.hex_60.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleThird
import Definitions.hex_43.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_LeafRootLocPf
import Definitions.hex_04.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTorsorRootsOfUnityListTorsionExistsOf
import Definitions.hex_2c.hex_aa.Def_Development_EtaleCohomology_TateTwists_HoldsOf
import Definitions.hex_51.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_EtaleFirstChernClassRepresentedByChernCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafA6nat_xy7V2Cut

theorem LateralTheory.E.LeafA6nat_xy7V2Cut.kumTExists : LateralTheory.E.CupProductRingLaws.LeafKumTExists := by sorry
