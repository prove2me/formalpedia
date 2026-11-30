-- Prove2me | Theorems.hex_1f.hex_60.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_opnMap_comp__003ba75864ae
-- name    : P2M_LateralTheory_CohomologicalPurity_TubeCut_opnMap_comp__003ba75864ae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:45.483439+00:00
-- url     : https://prove2.me/theorems/1f6060a4-572c-5eff-b9cd-dd9d1a6ac969
-- title:
--   P2 M Lateral Theory Cohomological Purity Tube Cut opn Map comp  003ba75864ae: P2 M Lateral Theory Cohomological Purity Tube Cut opn Map comp  003ba75864ae
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Tube Cut opn Map comp  003ba75864ae construction uses the P2 M Lateral Theory Cohomological Purity Tube Cut opn Map comp  003ba75864ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcAffPf.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcAffPf.lean#L17-L26

import Definitions.hex_d0.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfNbhd
import Definitions.hex_60.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcAffPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem P2M_LateralTheory_CohomologicalPurity_TubeCut_opnMap_comp__003ba75864ae {X'' X' X : Scheme.{0}} (k : X'' ⟶ X) (g : X'' ⟶ X') (f : X' ⟶ X) (hk : k = g ≫ f)
    (U'' : X''.Opens) (U' : X'.Opens) (U : X.Opens) (h1 : U'' ≤ g ⁻¹ᵁ U') (h2 : U' ≤ f ⁻¹ᵁ U)
    (h : U'' ≤ k ⁻¹ᵁ U) : opnMap k U'' U h = opnMap g U'' U' h1 ≫ opnMap f U' U h2 := by sorry

alias «LateralTheory».«CohomologicalPurity».«TubeCut».«opnMap_comp'» := P2M_LateralTheory_CohomologicalPurity_TubeCut_opnMap_comp__003ba75864ae
