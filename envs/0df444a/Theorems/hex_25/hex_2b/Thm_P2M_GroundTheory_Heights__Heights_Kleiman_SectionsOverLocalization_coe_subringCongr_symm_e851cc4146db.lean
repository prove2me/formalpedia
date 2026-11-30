-- Prove2me | Theorems.hex_25.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_symm_e851cc4146db
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_symm_e851cc4146db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:27.549661+00:00
-- url     : https://prove2.me/theorems/252b7768-2542-581a-a98c-bea49b90e3b4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr symm e851cc4146db: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr sym
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr symm e851cc4146db construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr symm e851cc4146db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L15-L17

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_symm_e851cc4146db {R : Type*} [Ring R] {s t : Subring R} (h : s = t) (x : t) :
    (((RingEquiv.subringCongr h).symm x : s) : R) = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«coe_subringCongr_symm» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_symm_e851cc4146db
