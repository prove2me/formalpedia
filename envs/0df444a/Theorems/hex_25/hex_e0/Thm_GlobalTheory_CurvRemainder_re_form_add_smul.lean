-- Prove2me | Theorems.hex_25.hex_e0.Thm_GlobalTheory_CurvRemainder_re_form_add_smul
-- name    : GlobalTheory.CurvRemainder.re_form_add_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:56.854365+00:00
-- url     : https://prove2.me/theorems/25e0d23a-937b-443a-b5fe-72f8096f0288
-- title:
--   Curv Remainder: re form add smul
-- statement:
--   The Curv Remainder construction uses the re form add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L82-L89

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

theorem GlobalTheory.CurvRemainder.re_form_add_smul {H : Matrix n n ℂ} (hH : H.PosSemidef) (Y v : n → ℂ) (c : ℂ) :
    (form H (Y + c • v) (Y + c • v)).re
      = (form H Y Y).re + 2 * (conj c * form H Y v).re + (form H (c • v) (c • v)).re := by sorry
