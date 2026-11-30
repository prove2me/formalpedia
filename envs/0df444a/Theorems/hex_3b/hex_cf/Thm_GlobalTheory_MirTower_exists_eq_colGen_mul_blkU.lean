-- Prove2me | Theorems.hex_3b.hex_cf.Thm_GlobalTheory_MirTower_exists_eq_colGen_mul_blkU
-- name    : GlobalTheory.MirTower.exists_eq_colGen_mul_blkU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:05:39.488235+00:00
-- url     : https://prove2.me/theorems/3bcf28c5-57f8-5126-beb8-5b0e845c0a4f
-- title:
--   Mir Tower: exists eq col Gen mul blk U
-- statement:
--   The Mir Tower construction uses the exists eq col Gen mul blk U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L153-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L153-L166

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

theorem GlobalTheory.MirTower.exists_eq_colGen_mul_blkU {n : ℕ} {u : GL (Fin a) R} (hu : u ∈ lateU R a n) :
    ∃ v ∈ colGen R a (n + 1), ∃ y : UnipotentBlockColumnIndex a n n → R, u = v * blkU y := by sorry
