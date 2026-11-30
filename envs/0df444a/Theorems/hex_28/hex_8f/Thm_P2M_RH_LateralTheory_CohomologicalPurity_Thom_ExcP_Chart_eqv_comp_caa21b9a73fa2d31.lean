-- Prove2me | Theorems.hex_28.hex_8f.Thm_P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_comp_caa21b9a73fa2d31
-- name    : P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_comp_caa21b9a73fa2d31
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:39.136129+00:00
-- url     : https://prove2.me/theorems/288f0c63-f435-5659-a033-9f21244f0c1e
-- title:
--   P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv comp caa21b9a73fa2d31: P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv comp caa21b9a73fa2d31
-- statement:
--   The P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv comp caa21b9a73fa2d31 construction uses the P2 M RH Lateral Theory Cohomological Purity Thom Exc P Chart eqv comp caa21b9a73fa2d31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvLPf.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvLPf.lean#L30-L34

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

theorem P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_comp_caa21b9a73fa2d31 (R : Type) [CommRing R] {E E' E'' : Spc} (f : E ⟶ E') (g : E' ⟶ E'') (F : Shv R)
    (hf : Eqv R f F) (hg : Eqv R g F) : Eqv R (f ≫ g) F := by sorry

alias «LateralTheory».«CohomologicalPurity».«Thom».«ExcP».«Chart».«eqv_comp» := P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_comp_caa21b9a73fa2d31
