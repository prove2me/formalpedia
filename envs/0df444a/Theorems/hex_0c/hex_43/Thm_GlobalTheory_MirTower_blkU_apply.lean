-- Prove2me | Theorems.hex_0c.hex_43.Thm_GlobalTheory_MirTower_blkU_apply
-- name    : GlobalTheory.MirTower.blkU_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:34:07.257499+00:00
-- url     : https://prove2.me/theorems/0c4300ab-21fb-5fff-a345-f9f86578d00d
-- title:
--   Mir Tower: blk U apply
-- statement:
--   The Mir Tower construction uses the blk U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L97-L100

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.MirTower.blkU_apply {n : ℕ} (y : UnipotentBlockColumnIndex a n n → R) (i k : Fin a) :
    (blkU y : GL (Fin a) R).val i k = (1 : Matrix (Fin a) (Fin a) R) i k +
      if h : (i : ℕ) < n ∧ n ≤ (k : ℕ) ∧ (k : ℕ) ≤ n then y ⟨(i, k), h⟩ else 0 := by sorry
