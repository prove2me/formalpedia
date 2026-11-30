-- Prove2me | Theorems.hex_32.hex_64.Thm_GlobalTheory_CurvRemainder_form_comb
-- name    : GlobalTheory.CurvRemainder.form_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:32.522885+00:00
-- url     : https://prove2.me/theorems/32645940-9983-4f60-8859-1f3d2d8645f6
-- title:
--   Curv Remainder: form comb
-- statement:
--   The Curv Remainder construction uses the form comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L13-L16

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.form_comb (P₀ P : Matrix n n ℂ) (σ : ℝ) (x y : n → ℂ) :
    form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) x y
      = ((1 - σ : ℝ) : ℂ) * form P₀ x y + (σ : ℂ) * form P x y := by sorry
