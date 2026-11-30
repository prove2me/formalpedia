-- Prove2me | Theorems.hex_35.hex_8c.Thm_GlobalTheory_ParahoricTranslate_isUnit_det_one_add_nonunit_smul
-- name    : GlobalTheory.ParahoricTranslate.isUnit_det_one_add_nonunit_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:00:56.641192+00:00
-- url     : https://prove2.me/theorems/358ce4ed-6f71-4d39-bd33-8e7dc43de024
-- title:
--   Parahoric Translate: is Unit det one add nonunit smul
-- statement:
--   The Parahoric Translate construction uses the is Unit det one add nonunit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameTranslateLatticeCosetSubset.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameTranslateLatticeCosetSubset.lean#L6-L20

import Mathlib
import Definitions.hex_47.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.ParahoricTranslate

theorem GlobalTheory.ParahoricTranslate.isUnit_det_one_add_nonunit_smul {O : Type} [CommRing O] [IsLocalRing O] {r : ℕ} (ϖ : O)
    (hϖ : ¬ IsUnit ϖ) (Z : Matrix (Fin r) (Fin r) O) :
    IsUnit (1 + ϖ • Z).det := by sorry
