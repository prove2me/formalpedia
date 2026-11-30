-- Prove2me | solution 1 for P2M_GlobalTheory_CharpolyIso_exists_equiv_of_charpoly_eq__82c7f1d3030f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:08:14.505+00:00
-- url     : https://prove2.me/submissions/c9d3ca43-a413-4cf9-b6dc-746d50de8dfb

import Mathlib
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqHypotheses
import Theorems.hex_de.hex_cb.Thm_GlobalTheory_CharpolyIso_exists_equiv_of_charpoly_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharpolyIso
open Module Polynomial GlobalTheory.TraceIso
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
namespace GlobalTheory.CharpolyIso
theorem _root_.solution : ∀ {k Γ V W : Type} [Field k] [Monoid Γ] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] (ρ : Representation k Γ V)
    (σ : Representation k Γ W), ρ.IsSemisimpleRepresentation → σ.IsSemisimpleRepresentation →
    (∀ a : MonoidAlgebra k Γ, LinearMap.charpoly (ρ.asAlgebraHom a) =
      LinearMap.charpoly (σ.asAlgebraHom a)) →
    ∃ e : V ≃ₗ[k] W, ∀ g v, e (ρ g v) = σ g (e v) :=
  fun ρ σ hρ hσ h => exists_equiv_of_charpoly_eq ρ σ hρ hσ h
end GlobalTheory.CharpolyIso
