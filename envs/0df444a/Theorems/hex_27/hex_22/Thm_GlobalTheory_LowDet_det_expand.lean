-- Prove2me | Theorems.hex_27.hex_22.Thm_GlobalTheory_LowDet_det_expand
-- name    : GlobalTheory.LowDet.det_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:07.279133+00:00
-- url     : https://prove2.me/theorems/272299b3-9b6f-5875-9bd9-cbe64f13e2c6
-- title:
--   Low Det: det expand
-- statement:
--   The Low Det construction uses the det expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L188-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L188-L230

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
variable {B m μ : Type} [CommRing B] [Fintype m] [DecidableEq m] [Fintype μ] [DecidableEq μ]

theorem GlobalTheory.LowDet.det_expand (x y : B) (hx : x * x = 0) (hy : y ^ Fintype.card μ = 0) (D : Matrix m (m ⊕ μ) B)
    (w : Matrix μ (m ⊕ μ) B) :
    (fromRows D (y • fromCols 0 1 + x • w)).det = x * y ^ (Fintype.card μ - 1) *
      ∑ j, ((fromRows D (fromCols 0 1)).updateRow (Sum.inr j) (w j)).det := by sorry
