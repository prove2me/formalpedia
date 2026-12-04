-- Prove2me | Theorems.hex_15.hex_04.Thm_GlobalTheory_PHomCalc_RightAffine_const_mul
-- name    : GlobalTheory.PHomCalc.RightAffine.const_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:08.318139+00:00
-- url     : https://prove2.me/theorems/15045b8e-8ae4-5244-ada1-af350093b107
-- title:
--   Right Affine: const mul
-- statement:
--   The Right Affine construction uses the const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L39-L42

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

theorem GlobalTheory.PHomCalc.RightAffine.const_mul {f : ℝ → ℝ} {r k : ℝ} (c : ℝ) (hf : RightAffine f r k) :
    RightAffine (fun t => c * f t) r (c * k) := by sorry
