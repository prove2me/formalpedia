-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.orth_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:31:24.439117+00:00
-- url     : https://prove2.me/submissions/d7ba9ef9-594d-4196-8108-1f838693f0f1

import Mathlib
import Definitions.hex_4f.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosureOrbits_FinClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Γ : Type*}
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution (ρ : Γ → H →ₗ[ℂ] H) (hρ : ∀ g, ∃ g', ∀ x y, ⟪x, ρ g y⟫_ℂ = ⟪ρ g' x, y⟫_ℂ)
    {S : Submodule ℂ H} (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) : ∀ g, ∀ x ∈ Sᗮ, ρ g x ∈ Sᗮ := by
  intro g x hx
  obtain ⟨g', h⟩ := hρ g
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [h]
  exact hx _ (hS g' u hu)
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
