-- Prove2me | Theorems.hex_1e.hex_b5.Thm_UpperTheory_TNZ_Grp_step_suppProd
-- name    : UpperTheory.TNZ.Grp.step_suppProd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:02:49.339548+00:00
-- url     : https://prove2.me/theorems/1eb543d0-76f6-545b-9cf6-b00c96d24cd2
-- title:
--   Grp: step supp Prod
-- statement:
--   The Grp construction uses the step supp Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SupportProduct.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SupportProduct.lean#L18-L22

import Definitions.hex_57.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTop
import Definitions.hex_0b.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLat
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Definitions.hex_c8.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLift
import Definitions.hex_cd.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTwBasic
import Definitions.hex_08.hex_49.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpRes
import Definitions.hex_cb.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpPiEta
import Definitions.hex_28.hex_01.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpOrd
import Definitions.hex_8e.hex_2c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpPiSub
import Definitions.hex_fc.hex_72.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpSupp
import Definitions.hex_f8.hex_9b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CuspidalSupport2
import Definitions.hex_30.hex_a6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ProductIrreducible2
import Definitions.hex_60.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorVector
import Definitions.hex_6d.hex_f9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SupportProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp

theorem UpperTheory.TNZ.Grp.step_suppProd {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} (G : Grp k n) : G.SupportOfProductProp := by sorry
