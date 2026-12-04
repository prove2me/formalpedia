-- Prove2me | Theorems.hex_21.hex_d8.Thm_GlobalTheory_PHomCalc_RightAffine_add_linear
-- name    : GlobalTheory.PHomCalc.RightAffine.add_linear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:20:05.341534+00:00
-- url     : https://prove2.me/theorems/21d861ba-bbf2-575c-8c40-4eae035e6463
-- title:
--   Right Affine: add linear
-- statement:
--   The Right Affine construction uses the add linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L34-L37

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

theorem GlobalTheory.PHomCalc.RightAffine.add_linear {f : ℝ → ℝ} {r k : ℝ} (c : ℝ) (hf : RightAffine f r k) :
    RightAffine (fun t => f t + c * t) r (k + c) := by sorry
