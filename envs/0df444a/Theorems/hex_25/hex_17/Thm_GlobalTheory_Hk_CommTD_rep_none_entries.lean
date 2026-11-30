-- Prove2me | Theorems.hex_25.hex_17.Thm_GlobalTheory_Hk_CommTD_rep_none_entries
-- name    : GlobalTheory.Hk.CommTD.rep_none_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:06:43.798165+00:00
-- url     : https://prove2.me/theorems/25170e1c-227e-53a3-bf34-f2e3bde435c6
-- title:
--   Comm TD: rep none entries
-- statement:
--   The Comm TD construction uses the rep none entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L37-L40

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

theorem GlobalTheory.Hk.CommTD.rep_none_entries (q : ℕ) (w : SL(2, ℤ)) :
    rep q w none 0 0 = q * w 0 0 ∧ rep q w none 0 1 = w 0 1 ∧
      rep q w none 1 0 = q * w 1 0 ∧ rep q w none 1 1 = w 1 1 := by sorry
