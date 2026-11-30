-- Prove2me | Theorems.hex_11.hex_ea.Thm_P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_section_3c7913193e8dbc26
-- name    : P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_section_3c7913193e8dbc26
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:32.920238+00:00
-- url     : https://prove2.me/theorems/11ea322b-34fa-483f-87c7-a74f876cb644
-- title:
--   P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv of section 3c7913193e8dbc26: P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv of section 3c7913193e8dbc26
-- statement:
--   The P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv of section 3c7913193e8dbc26 construction uses the P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv of section 3c7913193e8dbc26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvLPf.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvLPf.lean#L36-L44

import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_section_3c7913193e8dbc26 (R : Type) [CommRing R] {E E' : Spc} (g : E ⟶ E') (s : E' ⟶ E) (F : Shv R)
    (h : g ≫ s = 𝟙 _) (hs : Eqv R s F) : Eqv R g F := by sorry

alias «LateralTheory».«CohomologicalPurity».«Thom».«ExcP».«Chart».«eqv_of_section» := P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_section_3c7913193e8dbc26
