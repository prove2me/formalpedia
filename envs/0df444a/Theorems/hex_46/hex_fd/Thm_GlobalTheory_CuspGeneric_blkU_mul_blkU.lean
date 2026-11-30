-- Prove2me | Theorems.hex_46.hex_fd.Thm_GlobalTheory_CuspGeneric_blkU_mul_blkU
-- name    : GlobalTheory.CuspGeneric.blkU_mul_blkU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:27:38.194461+00:00
-- url     : https://prove2.me/theorems/46fd83a1-bd9a-5f6a-8dc8-c3dd763c9bbd
-- title:
--   Cusp Generic: blk U mul blk U
-- statement:
--   The Cusp Generic construction uses the blk U mul blk U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColumnWhittakerTransformKeepsLaterLaw.lean#L60-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColumnWhittakerTransformKeepsLaterLaw.lean#L60-L81

import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
noncomputable section
open GlobalTheory GlobalTheory.CuspGeneric
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.CuspGeneric.blkU_mul_blkU {j k : ℕ} (hjk : j < k) (x : UnipotentBlockColumnIndex a j j → R) (y : UnipotentBlockColumnIndex a k k → R) :
    (blkU x : GL (Fin a) R) * blkU y =
      blkU (fun t : UnipotentBlockColumnIndex a k k => y t + (posM (Subtype.val : UnipotentBlockColumnIndex a j j → Fin a × Fin a) x *
        posM (Subtype.val : UnipotentBlockColumnIndex a k k → Fin a × Fin a) y) t.1.1 t.1.2) * blkU x := by sorry
