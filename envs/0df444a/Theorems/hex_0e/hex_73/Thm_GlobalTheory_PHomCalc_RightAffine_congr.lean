-- Prove2me | Theorems.hex_0e.hex_73.Thm_GlobalTheory_PHomCalc_RightAffine_congr
-- name    : GlobalTheory.PHomCalc.RightAffine.congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:23:01.978434+00:00
-- url     : https://prove2.me/theorems/0e73bfa6-899c-5418-954d-dd29e2c2a9f7
-- title:
--   Right Affine: congr
-- statement:
--   The Right Affine construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L58-L65

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc

theorem GlobalTheory.PHomCalc.RightAffine.congr {f g : ℝ → ℝ} {r k ε : ℝ} (hε : 0 < ε)
    (hfg : ∀ t ∈ Set.Icc r (r + ε), f t = g t) (hf : RightAffine f r k) : RightAffine g r k := by sorry
