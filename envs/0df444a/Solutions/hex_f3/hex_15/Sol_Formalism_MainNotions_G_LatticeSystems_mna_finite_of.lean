-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.mna_finite_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:41.924893+00:00
-- url     : https://prove2.me/submissions/f7db34b5-a06d-4925-ae13-ad994b7050b5

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_7f.hex_4f.Thm_Formalism_MainNotions_G_LatticeSystems_fn_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (hH : RestHfin G) (h2 : G.FinClasses) : Module.Finite G.O G.Mna := by
  classical
  choose R hR1 hR2 using h2
  have hS : ∀ x : (Σ i : G.comp, ↥(R i)), ∃ S : Finset G.P.Xsp,
      G.P.Htup x.2.1 ≤ Submodule.span G.O (↑S : Set G.P.Xsp) := fun x => hH _ (hR1 x.1 _ x.2.2)
  choose S hS using hS
  let f : ↥G.Mna →ₗ[G.O] (∀ x : (Σ i : G.comp, ↥(R i)), ↥(Submodule.span G.O (↑(S x) : Set G.P.Xsp))) :=
    LinearMap.pi fun x => LinearMap.codRestrict _
      ((LinearMap.proj x.2.1) ∘ₗ (LinearMap.proj x.1) ∘ₗ G.Mna.subtype)
      (fun F => hS x ((fn_mem G F.2 x.1).1 _ (hR1 x.1 _ x.2.2)))
  have : ∀ x : (Σ i : G.comp, ↥(R i)), IsNoetherian G.O ↥(Submodule.span G.O (↑(S x) : Set G.P.Xsp)) :=
    fun x => isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Finset.finite_toSet _))
  apply Module.Finite.of_injective f
  rw [injective_iff_map_eq_zero]
  intro F hF0
  apply Subtype.ext
  funext i L
  show F.1 i L = 0
  by_cases hL : G.P.IsLatTup L
  · obtain ⟨L₀, hL₀, γ, rfl⟩ := hR2 i L hL
    have h0 : F.1 i L₀ = 0 := congrArg Subtype.val (congrFun hF0 ⟨i, ⟨L₀, hL₀⟩⟩)
    rw [(fn_mem G F.2 i).2.2 γ L₀, h0, map_zero, smul_zero]
  · exact (fn_mem G F.2 i).2.1 L hL
end Formalism.MainNotions.G.LatticeSystems
