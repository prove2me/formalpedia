-- Prove2me | Theorems.hex_38.hex_22.Thm_P2M_GlobalTheory_LocAzumaya_stdBasis_repr_apply__07011e106769
-- name    : P2M_GlobalTheory_LocAzumaya_stdBasis_repr_apply__07011e106769
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:28:27.679153+00:00
-- url     : https://prove2.me/theorems/382255a0-9dc8-5b7d-8cd9-cec5d8ad25a0
-- title:
--   P2 M Global Theory Loc Azumaya std Basis repr apply  07011e106769: P2 M Global Theory Loc Azumaya std Basis repr apply  07011e106769
-- statement:
--   The P2 M Global Theory Loc Azumaya std Basis repr apply  07011e106769 construction uses the P2 M Global Theory Loc Azumaya std Basis repr apply  07011e106769 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L14-L15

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

theorem P2M_GlobalTheory_LocAzumaya_stdBasis_repr_apply__07011e106769 (M : Matrix ι ι A) (k l : ι) :
    (Matrix.stdBasis A ι ι).repr M (k, l) = M k l := by sorry

alias «GlobalTheory».«LocAzumaya».«stdBasis_repr_apply'» := P2M_GlobalTheory_LocAzumaya_stdBasis_repr_apply__07011e106769
