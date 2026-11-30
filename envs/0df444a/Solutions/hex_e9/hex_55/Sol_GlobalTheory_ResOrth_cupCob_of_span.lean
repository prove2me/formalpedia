-- Prove2me | solution 1 for GlobalTheory.ResOrth.cupCob_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:38.063805+00:00
-- url     : https://prove2.me/submissions/2d534d3e-4945-4005-868b-2472cd5aded2

import Mathlib
import Definitions.hex_53.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLatticeStatement
import Definitions.hex_5b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CobOfGen
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_2b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonal
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_ResOrth_mem_of_mk_mem_span
import Theorems.hex_af.hex_08.Thm_GlobalTheory_ResOrth_cupCob_of_left_coboundary
import Theorems.hex_57.hex_4e.Thm_GlobalTheory_ResOrth_cupCob_of_right_coboundary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResOrth
variable {Γ k M M' : Type} [Group Γ] [TopologicalSpace Γ] [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] (χ : Γ → k) (ρ : Representation k Γ M) (ρ' : Representation k Γ M') (P : M →ₗ[k] M' →ₗ[k] k)
variable [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace M'] [DiscreteTopology M']
  [ContinuousConstSMul k M] [ContinuousConstSMul k M']
variable {χ ρ ρ' P}
namespace GlobalTheory.ResOrth
theorem _root_.solution (hP : ∀ g x y, P (ρ g x) (ρ' g y) = χ g * P x y) (hρ' : ContAction ρ')
    {S : Set (H1 ρ)} {S' : Set (H1 ρ')} (p : Z1 ρ → Prop) (p' : Z1 ρ' → Prop)
    (hS : ∀ ξ ∈ S, ∃ z, p z ∧ ξ = Submodule.Quotient.mk z) (hS' : ∀ ξ ∈ S', ∃ z, p' z ∧ ξ = Submodule.Quotient.mk z)
    (h : ∀ z z', p z → p' z' → CupCob χ ρ' P z.1 z'.1) (x : Z1 ρ) (y : Z1 ρ')
    (hx : Submodule.Quotient.mk x ∈ Submodule.span k S) (hy : Submodule.Quotient.mk y ∈ Submodule.span k S') :
    CupCob χ ρ' P x.1 y.1 := by
  refine mem_of_mk_mem_span (A := (leftPerp χ ρ' P y.1).comap (Z1 ρ).subtype)
    (fun z hz => cupCob_of_left_coboundary hP hz y.2) (fun ξ hξ => ?_) hx
  obtain ⟨z, hz, rfl⟩ := hS ξ hξ
  refine ⟨z, ?_, rfl⟩
  refine mem_of_mk_mem_span (A := (rightPerp χ ρ' P z.1).comap (Z1 ρ').subtype)
    (fun z' hz' => cupCob_of_right_coboundary hP hρ' z.2 hz') (fun ξ' hξ' => ?_) hy
  obtain ⟨z', hz', rfl⟩ := hS' ξ' hξ'
  exact ⟨z', h z z' hz hz', rfl⟩
end GlobalTheory.ResOrth
