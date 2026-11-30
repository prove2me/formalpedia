-- Prove2me | solution 1 for Formalism.L2.G.Model.psi_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:40:36.273713+00:00
-- url     : https://prove2.me/submissions/22c83700-27a2-44a6-b3d1-0206913f32c1

import Definitions.hex_85.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideDef
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
import Theorems.hex_31.hex_18.Thm_Formalism_L2_G_Model_prodBasis
import Theorems.hex_42.hex_8d.Thm_Formalism_L2_G_Model_repr_prod
import Theorems.hex_ca.hex_6f.Thm_Formalism_L2_G_Model_beta_dualB
import Theorems.hex_f7.hex_59.Thm_Formalism_L2_G_Model_dualB_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {Kf : Type} [Field Kf] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (V : S → Submodule Kf (MvPolynomial (Fin k × Fin n) Kf))
    (β : ∀ s, V s ≃ₗ[Kf] Module.Dual Kf (V s)) {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (b : ∀ s, Module.Basis (I s) Kf (V s)) :
    ∃ Ψ : Module.Dual Kf (tensorLat Kf Kf V) ≃ₗ[Kf] tensorLat Kf Kf V,
      ∀ (Z : ∀ s, Module.Basis (I s) Kf (V s)) (z z' : Module.Basis (∀ s, I s) Kf (tensorLat Kf Kf V)),
        (∀ i, ((z i : tensorLat Kf Kf V) : MvPolynomial (S × (Fin k × Fin n)) Kf) =
          ∏ s, blockEmb Kf s ((Z s (i s) : V s) : MvPolynomial (Fin k × Fin n) Kf)) →
        (∀ i, ((z' i : tensorLat Kf Kf V) : MvPolynomial (S × (Fin k × Fin n)) Kf) =
          ∏ s, blockEmb Kf s ((dualB (β s) (Z s) (i s) : V s) : MvPolynomial (Fin k × Fin n) Kf)) →
        ∀ j, Ψ (z.coord j) = z' j := by
  obtain ⟨x, hx⟩ := prodBasis V b
  obtain ⟨x', hx'⟩ := prodBasis V (fun s => dualB (β s) (b s))
  refine ⟨x.dualBasis.equiv x' (Equiv.refl _), ?_⟩
  intro Z z z' hz hz' j
  have hΨ : ∀ (φ : Module.Dual Kf (tensorLat Kf Kf V)) i,
      x'.repr ((x.dualBasis.equiv x' (Equiv.refl _)) φ) i = φ (x i) := by
    intro φ i
    have h1 : (x.dualBasis.equiv x' (Equiv.refl _)) φ = ∑ a, φ (x a) • x' a := by
      conv_lhs => rw [← x.dualBasis.sum_repr φ]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul, Module.Basis.equiv_apply, Module.Basis.dualBasis_repr, Equiv.refl_apply]
    rw [h1, x'.repr_sum_self]
  apply x'.ext_elem
  intro i
  rw [hΨ, Module.Basis.coord_apply, repr_prod V Z z hz (fun s => b s (i s)) (x i) (hx i) j,
    repr_prod V (fun s => dualB (β s) (b s)) x' hx' (fun s => dualB (β s) (Z s) (j s)) (z' j) (hz' j) i]
  apply Finset.prod_congr rfl
  intro s _
  rw [dualB_repr, beta_dualB, Module.Basis.coord_apply]
end Formalism.L2.G.Model
