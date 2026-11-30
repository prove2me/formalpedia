-- Prove2me | Theorems.hex_2b.hex_56.Thm_GlobalTheory_FlatTransl_fderiv_fderiv_I_smul
-- name    : GlobalTheory.FlatTransl.fderiv_fderiv_I_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:02:03.040868+00:00
-- url     : https://prove2.me/theorems/2b565700-e213-4236-b37d-c065fa56494a
-- title:
--   Flat Transl: fderiv fderiv I smul
-- statement:
--   The Flat Transl construction uses the fderiv fderiv I smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlat.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlat.lean#L16-L35

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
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
noncomputable section
open GlobalTheory GlobalTheory.FlatTransl
open Filter Topology
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.FlatTransl.fderiv_fderiv_I_smul {U : Set (Pt E g)} (hU : IsOpen U) {T : Pt E g → Pt E g}
    (hTd : DifferentiableOn ℂ T U) {P : Pt E g} (hP : P ∈ U)
    (hD : DifferentiableAt ℝ (fderiv ℝ T) P) (w c : Pt E g) :
    fderiv ℝ (fderiv ℝ T) P w (Complex.I • c) = Complex.I • fderiv ℝ (fderiv ℝ T) P w c := by sorry
