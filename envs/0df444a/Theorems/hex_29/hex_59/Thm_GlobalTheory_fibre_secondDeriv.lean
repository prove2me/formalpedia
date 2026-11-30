-- Prove2me | Theorems.hex_29.hex_59.Thm_GlobalTheory_fibre_secondDeriv
-- name    : GlobalTheory.fibre_secondDeriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:33.337213+00:00
-- url     : https://prove2.me/theorems/29592ceb-3502-4cf5-a36f-36dfc383b3d3
-- title:
--   Global Theory: fibre second Deriv
-- statement:
--   The Global Theory construction uses the fibre second Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqualDifferencePluriharmonic.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqualDifferencePluriharmonic.lean#L8-L32

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqualDifferencePluriharmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.fibre_secondDeriv {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Set E)
    (hB : IsOpen B) (b : E) (hb : b ∈ B) (F : Pt E g → ℝ) (hF : ContDiffOn ℝ ∞ F (cov B g))
    (c z : Fin g → ℂ) :
    DifferentiableAt ℝ (fun y => fderiv ℝ (fun z : Fin g → ℂ => F (b, z)) y c) z ∧
    ∀ w, fderiv ℝ (fun y => fderiv ℝ (fun z : Fin g → ℂ => F (b, z)) y c) z w =
      fderiv ℝ (fun Q => fderiv ℝ F Q (0, c)) (b, z) (0, w) := by sorry
