-- Prove2me | solution 1 for GlobalTheory.T.gelfand_operator_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:23.491043+00:00
-- url     : https://prove2.me/submissions/df2971d5-02c9-4649-a6b4-ebd9d8b76b48

import Mathlib
import Definitions.hex_1c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtension
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtensionStatement
import Theorems.hex_b3.hex_ac.Thm_GlobalTheory_GelfCentral_gelf_central


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (m : ℤ) (f f' : Matrix (Fin n) (Fin n) ℂ → ℂ), (∀ z : ℂ, ‖z‖ = 1 → ∀ g ∈ SUset ε, f (z • g) = z ^ m * f' g) → SmoothS ε f' → SmoothOnG ε f ∧ ∀ (k : ℕ) (z : ℂ), ‖z‖ = 1 → ∀ g ∈ SUset ε, gelf ε k f (z • g) = z ^ m * (((m : ℂ) / n) ^ (k + 1) * n * f' g + ∑ j ∈ range (k + 1), ((k + 1).choose (j + 1) : ℂ) * ((m : ℂ) / n) ^ (k - j) * gelfS ε j f' g) := by
  first | exact @GlobalTheory.GelfCentral.gelf_central | exact GlobalTheory.GelfCentral.gelf_central | (intros; apply GlobalTheory.GelfCentral.gelf_central <;> assumption)
end _root_.GlobalTheory.T
