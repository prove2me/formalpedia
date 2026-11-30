-- Prove2me | solution 1 for GlobalTheory.T.thetaTripleConstant_eq_cocycle_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:56:35.604108+00:00
-- url     : https://prove2.me/submissions/0be1176c-8f00-4711-b44b-3e8dc67f909e

import Mathlib
import Definitions.hex_ff.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqCocycleSum
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_77.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqCocycleSumStatement
import Theorems.hex_6e.hex_55.Thm_GlobalTheory_TripleConstant_mu_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Tor D) (N N' : ℕ) (A₁ A₂ A₃ : AddSubgroup (VC D N N')) (e : VC D N N' → ℂ) (μ : ℂ), Trip D T A₁ A₂ A₃ e μ → ∃ r : ℝ, 0 < r ∧ μ * (r : ℂ) = ∑ᶠ p : (A₃ ⧸ A₂.addSubgroupOf A₃) × (A₂ ⧸ A₁.addSubgroupOf A₂), (if ((Quotient.out p.1 : A₃) : VC D N N') + ((Quotient.out p.2 : A₂) : VC D N N') ∈ A₁ then bc D T ((Quotient.out p.1 : A₃) : VC D N N') ((Quotient.out p.2 : A₂) : VC D N N') else 0) := by
  first | exact @GlobalTheory.TripleConstant.mu_form | exact GlobalTheory.TripleConstant.mu_form | (intros; apply GlobalTheory.TripleConstant.mu_form <;> assumption)
end _root_.GlobalTheory.T
