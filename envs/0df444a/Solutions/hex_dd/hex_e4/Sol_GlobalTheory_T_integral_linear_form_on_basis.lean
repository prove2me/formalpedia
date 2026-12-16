-- Prove2me | solution 1 for GlobalTheory.T.integral_linear_form_on_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:57.247176+00:00
-- url     : https://prove2.me/submissions/9542b0ed-7681-4c33-a9a9-ea5c0eadfe66

import Mathlib
import Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasis
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_3d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasisStatement
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_BalExt_exists_linearForm_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite ℤ X] (m : ℕ)
    (γ : Fin m → LinearMap.BilinForm ℤ X) (hγ : ∀ i, γ i ∈ GlobalTheory.PolFan.balForms bar X),
    GlobalTheory.Toroidal.IsPartOfBasis (fun i => (⟨γ i, hγ i⟩ : GlobalTheory.PolFan.balForms bar X)) →
    ∀ w : Fin m → ℤ, ∃ ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, ∀ i, ℓ (γ i) = w i := by
  first | exact @GlobalTheory.BalExt.exists_linearForm_ext | exact GlobalTheory.BalExt.exists_linearForm_ext | (intros; apply GlobalTheory.BalExt.exists_linearForm_ext <;> assumption)
end _root_.GlobalTheory.T
