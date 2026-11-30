-- Prove2me | solution 1 for GlobalTheory.T.additive_period_exponent_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:19:48.394518+00:00
-- url     : https://prove2.me/submissions/a08f49ff-41bd-4216-bb86-94a82e027821

import Mathlib
import Definitions.hex_8e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinear
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Theorems.hex_b0.hex_46.Thm_GlobalTheory_HalfPeriodChar_flat_of_exp_eq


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → IsPreconnected U → ∀ (s : Fl g → E → ℂ) (a : E → Fin g → ℂ), (∀ l ∈ stdLat g, ContinuousOn (s l) U) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b ∈ U, s (l + l') b = s l b + s l' b) → DifferentiableOn ℂ a U → (∀ l ∈ stdLat g, ∀ b ∈ U, Complex.exp (a b ⬝ᵥ per (τ b) l) = Complex.exp (4 * π * Complex.I * s l b)) → ∃ x : Fl g, IsBundleIso U τ (stdLat g) (fun l _ => Complex.exp (2 * π * Complex.I * (-(riem x l : ℂ)))) (fun l P => Complex.exp (2 * π * Complex.I * s l P.1)) (fun P => Complex.exp (a P.1 ⬝ᵥ P.2 / 2)) := by
  first | exact @GlobalTheory.HalfPeriodChar.flat_of_exp_eq | exact GlobalTheory.HalfPeriodChar.flat_of_exp_eq | (intros; apply GlobalTheory.HalfPeriodChar.flat_of_exp_eq <;> assumption)
end _root_.GlobalTheory.T
