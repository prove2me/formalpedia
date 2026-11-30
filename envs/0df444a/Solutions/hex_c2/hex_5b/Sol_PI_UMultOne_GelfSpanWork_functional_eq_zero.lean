-- Prove2me | solution 1 for PI.UMultOne.GelfSpanWork.functional_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:38.222149+00:00
-- url     : https://prove2.me/submissions/87fd39fe-a0de-4458-bfb7-1722bd9605db

import Mathlib
import Definitions.hex_73.hex_96.Def_Formalism_PeriodIntegrals_UMultOne
import Definitions.hex_be.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralSpanAlgebra_Burnside
import Theorems.hex_24.hex_8f.Thm_PI_UMultOne_GelfSpanWork_spanAlg_toSubmodule
import Theorems.hex_3d.hex_4a.Thm_PI_UMultOne_GelfSpanWork_spanAlg_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UMultOne PI.UMultOne.GelfSpanWork
open Matrix Module
variable {G : Type} [Group G] {N : ℕ}
namespace PI.UMultOne.GelfSpanWork
theorem _root_.solution (ρ : G →* GL (Fin N) ℂ) (hI : Irr ρ)
    (ℓ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ)
    (h : ∀ g, ℓ ((ρ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 0) : ℓ = 0 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    ext T
    have : T = 0 := Subsingleton.elim _ _
    simp [this]
  let ℓ' : Module.End ℂ (Fin N → ℂ) →ₗ[ℂ] ℂ := ℓ ∘ₗ (Matrix.toLin' (R := ℂ) (m := Fin N) (n := Fin N)).symm.toLinearMap
  have hspan : Submodule.span ℂ (Set.range (repEnd ρ)) ≤ LinearMap.ker ℓ' := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    simp [ℓ', repEnd, h]
  have h' : ∀ f, ℓ' f = 0 := by
    intro f
    have hf : f ∈ Subalgebra.toSubmodule (spanAlg ρ) := spanAlg_eq_top ρ hN hI f
    rw [spanAlg_toSubmodule] at hf
    exact hspan hf
  ext T
  have := h' (Matrix.toLin' T)
  simpa [ℓ'] using this
end PI.UMultOne.GelfSpanWork
