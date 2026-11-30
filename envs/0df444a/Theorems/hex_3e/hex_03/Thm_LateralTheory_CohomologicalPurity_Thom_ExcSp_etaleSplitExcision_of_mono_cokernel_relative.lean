-- Prove2me | Theorems.hex_3e.hex_03.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_etaleSplitExcision_of_mono_cokernel_relative
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.etaleSplitExcision_of_mono_cokernel_relative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:27.326671+00:00
-- url     : https://prove2.me/theorems/3e03b161-2032-5f8c-a889-962470f95b0d
-- title:
--   Exc Sp: etale Split Excision of mono cokernel relative
-- statement:
--   The Exc Sp construction uses the etale Split Excision of mono cokernel relative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfCone.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfCone.lean#L44-L45

import Definitions.hex_7f.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPf
import Definitions.hex_45.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.etaleSplitExcision_of_mono_cokernel_relative (hM : LeafChainsMono) (hK : LeafCokIso) (hR : LeafHsRel) : LateralTheory.CohomologicalPurity.Thom.LeafExcSp := by sorry
