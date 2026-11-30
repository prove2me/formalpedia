-- Prove2me | Theorems.hex_3b.hex_06.Thm_GlobalTheory_Amp_NormalGram_Dj_eq
-- name    : GlobalTheory.Amp.NormalGram.Dj_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:19.578241+00:00
-- url     : https://prove2.me/theorems/3b0609fe-ac33-557f-8cb4-56f4dec7b9b3
-- title:
--   Normal Gram: Dj eq
-- statement:
--   The Normal Gram construction uses the Dj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramEqGramDetProjectionNormalForm.lean#L368-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramEqGramDetProjectionNormalForm.lean#L368-L378

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_7e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismPropertiesStatement
import Definitions.hex_50.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructureStatement
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramEqGramDetProjectionNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalGram
variable {k r : ℕ}

theorem GlobalTheory.Amp.NormalGram.Dj_eq {j : ℕ} (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mat k r) :
    Dj k r hj z z' g = ‖(Matrix.of fun b a : Fin j =>
      (g *ᵥ bvec (eI k r (Fin.castLE hj a))) (esI k r (Fin.castLE hj b))).det‖ := by sorry
