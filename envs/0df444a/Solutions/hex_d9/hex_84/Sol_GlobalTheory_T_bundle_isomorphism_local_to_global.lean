-- Prove2me | solution 1 for GlobalTheory.T.bundle_isomorphism_local_to_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:14.326005+00:00
-- url     : https://prove2.me/submissions/a0660540-664b-4ea1-8165-d2a0e7cc4b97

import Mathlib
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BundleIsoGlue_glue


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j₁ j₂ : Fl g → Pt E g → ℂ), (∀ l ∈ stdLat g, ∀ P ∈ cov B g, j₁ l P ≠ 0) → (∀ b ∈ B, ∃ U : Set E, IsOpen U ∧ b ∈ U ∧ U ⊆ B ∧ ∃ φ, IsBundleIso U τ (stdLat g) j₁ j₂ φ) → ∃ φ, IsBundleIso B τ (stdLat g) j₁ j₂ φ ∧ ∀ b ∈ B, φ (zeroSec g b) = 1 := by
  first | exact @GlobalTheory.BundleIsoGlue.glue | exact GlobalTheory.BundleIsoGlue.glue | (intros; apply GlobalTheory.BundleIsoGlue.glue <;> assumption)
end _root_.GlobalTheory.T
