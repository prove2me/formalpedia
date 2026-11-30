-- Prove2me | Theorems.hex_1b.hex_49.Thm_GlobalTheory_Hk_CommTD_zmod_of_mul
-- name    : GlobalTheory.Hk.CommTD.zmod_of_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:06:29.568209+00:00
-- url     : https://prove2.me/theorems/1b496829-624a-53be-970d-a312c31cc9e0
-- title:
--   Comm TD: zmod of mul
-- statement:
--   The Comm TD construction uses the zmod of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L69-L74

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD

theorem GlobalTheory.Hk.CommTD.zmod_of_mul {N l : ℕ} {x : ℤ} (h : ((x : ℤ) : ZMod (N * l)) = 0) :
    ((x : ℤ) : ZMod N) = 0 ∧ ((x : ℤ) : ZMod l) = 0 := by sorry
