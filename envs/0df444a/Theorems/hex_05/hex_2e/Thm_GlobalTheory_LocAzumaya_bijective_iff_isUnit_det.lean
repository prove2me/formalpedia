-- Prove2me | Theorems.hex_05.hex_2e.Thm_GlobalTheory_LocAzumaya_bijective_iff_isUnit_det
-- name    : GlobalTheory.LocAzumaya.bijective_iff_isUnit_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:06:12.69017+00:00
-- url     : https://prove2.me/theorems/052eb510-0250-4baa-91c0-e699f9270a18
-- title:
--   Loc Azumaya: bijective iff is Unit det
-- statement:
--   The Loc Azumaya construction uses the bijective iff is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L27-L43

import Mathlib
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Module
open GlobalTheory GlobalTheory.LocAzumaya
variable {A Λ : Type*} [CommRing A] [Ring Λ] [Algebra A Λ] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.LocAzumaya.bijective_iff_isUnit_det (b : Basis ι A Λ) :
    Function.Bijective (AlgHom.mulLeftRight A Λ) ↔ IsUnit (structMat b).det := by sorry
