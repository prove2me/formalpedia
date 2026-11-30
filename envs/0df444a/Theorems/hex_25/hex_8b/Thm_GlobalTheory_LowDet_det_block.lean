-- Prove2me | Theorems.hex_25.hex_8b.Thm_GlobalTheory_LowDet_det_block
-- name    : GlobalTheory.LowDet.det_block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:07.215144+00:00
-- url     : https://prove2.me/theorems/258bf6da-2bb7-5531-88ba-c1216e0c8125
-- title:
--   Low Det: det block
-- statement:
--   The Low Det construction uses the det block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L86-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L86-L109

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {R m n : Type} [CommRing R]

theorem GlobalTheory.LowDet.det_block [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (Φ : Matrix m m R) (C : Matrix m n R)
    (l : m) (j : n) (k U' : n → R) (U : m → R) :
    ((fromBlocks (Φ.updateRow l 0) (C.updateRow l k) 0 1).updateRow (Sum.inr j) (Sum.elim U U')).det
      = - (k j * ∑ c, U c * Φ.adjugate c l) := by sorry
