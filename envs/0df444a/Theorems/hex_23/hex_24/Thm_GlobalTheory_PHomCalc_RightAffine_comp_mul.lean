-- Prove2me | Theorems.hex_23.hex_24.Thm_GlobalTheory_PHomCalc_RightAffine_comp_mul
-- name    : GlobalTheory.PHomCalc.RightAffine.comp_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:59.462734+00:00
-- url     : https://prove2.me/theorems/23243f0a-d5a8-5197-ae9c-30de8e7d3bb2
-- title:
--   Right Affine: comp mul
-- statement:
--   The Right Affine construction uses the comp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L44-L56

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

theorem GlobalTheory.PHomCalc.RightAffine.comp_mul {f : ℝ → ℝ} {r r' k c : ℝ} (hc : 0 < c) (hcr : c * r = r')
    (hf : RightAffine f r' k) : RightAffine (fun t => f (c * t)) r (c * k) := by sorry
