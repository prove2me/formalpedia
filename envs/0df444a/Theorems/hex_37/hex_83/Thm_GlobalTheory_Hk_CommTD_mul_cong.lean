-- Prove2me | Theorems.hex_37.hex_83.Thm_GlobalTheory_Hk_CommTD_mul_cong
-- name    : GlobalTheory.Hk.CommTD.mul_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:06:13.752771+00:00
-- url     : https://prove2.me/theorems/37839ef1-8a53-52dd-9477-4f675238eedc
-- title:
--   Comm TD: mul cong
-- statement:
--   The Comm TD construction uses the mul cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L86-L94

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

theorem GlobalTheory.Hk.CommTD.mul_cong {N l : ℕ} (a b : Matrix (Fin 2) (Fin 2) ℤ) (ha : ((a 1 0 : ℤ) : ZMod (N * l)) = 0)
    (hb : ((b 1 0 : ℤ) : ZMod (N * l)) = 0) :
    (((a * b) 1 0 : ℤ) : ZMod (N * l)) = 0 ∧
      (((a * b) 0 0 : ℤ) : ZMod N) = ((a 0 0 : ℤ) : ZMod N) * ((b 0 0 : ℤ) : ZMod N) := by sorry
