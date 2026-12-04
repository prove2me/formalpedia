-- Prove2me | solution 1 for GlobalTheory.T.approx_complexPadic_coboundary_algebraic_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:43.302866+00:00
-- url     : https://prove2.me/submissions/f33061a1-90e6-4301-906f-313bbc81bb1e

import Mathlib
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproxComplexPadicCoboundaryAlgebraicInteger
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproxComplexPadicCoboundaryAlgebraicIntegerStatement
import Theorems.hex_b9.hex_64.Thm_GlobalTheory_PMon_Ram_approx_algebraic_integer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (S : Set (GQ l)) (x : ℂ_[l]) (a : GQ l → ℤ_[l]), (∀ σ ∈ S, ‖Formalism.Per.σC σ x - x - algebraMap ℚ_[l] ℂ_[l] (a σ : ℚ_[l])‖ ≤ ((l : ℝ)⁻¹) ^ r) → ∃ (y : Om l) (b : GQ l → ℤ), (∀ σ ∈ S, ‖σ y - y - (b σ : Om l)‖ ≤ ((l : ℝ)⁻¹) ^ r) ∧ ∀ σ, (l : ℤ) ^ r ∣ b σ → (l : ℤ_[l]) ^ r ∣ a σ := by
  first | exact @GlobalTheory.PMon.Ram.approx_algebraic_integer | exact GlobalTheory.PMon.Ram.approx_algebraic_integer | (intros; apply GlobalTheory.PMon.Ram.approx_algebraic_integer <;> assumption)
end _root_.GlobalTheory.T
