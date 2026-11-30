-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_restrict_8f205dd7fca6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:42.559833+00:00
-- url     : https://prove2.me/submissions/0464b30a-aca0-4151-9c3b-0b9f74ecc2fd

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_90.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInside
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.Model
namespace IsVectorBundle
theorem _root_.solution {U Y : Scheme.{u}} (g : U ⟶ Y) [IsOpenImmersion g] {M : Y.Modules}
    (hM : IsVectorBundle M) : IsVectorBundle (M.restrict g) := by
  intro x
  obtain ⟨V, -, hxV, n, s, hs⟩ := hM (g.base x)
  obtain ⟨U', hU', hxU', hU'V⟩ := Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens
    (show x ∈ g ⁻¹ᵁ V from hxV)
  have hle : g ''ᵁ U' ≤ V := (Scheme.Hom.image_mono g hU'V).trans (g.image_preimage_le V)
  refine ⟨U', hU', hxU', n, fun i => (M.presheaf.map (homOfLE hle).op).hom (s i), ?_⟩
  intro V' h
  have hV' : g ''ᵁ V' ≤ V := (Scheme.Hom.image_mono g h).trans hle
  have key : (fun r : Fin n → Γ(U, V') => ∑ i, r i •
      ((M.restrict g).presheaf.map (homOfLE h).op).hom
        ((M.presheaf.map (homOfLE hle).op).hom (s i))) =
      (fun r : Fin n → Γ(Y, g ''ᵁ V') => ∑ i, r i • (M.presheaf.map (homOfLE hV').op).hom (s i)) ∘
        (fun r i => (g.appIso V').inv (r i)) := by
    funext r
    simp only [Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (g.appIso V').inv (r i) • (M.presheaf.map (homOfLE (Scheme.Hom.image_mono g h)).op).hom
        ((M.presheaf.map (homOfLE hle).op).hom (s i)) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [key]
  refine (hs _ hV').comp ?_
  have e : Function.Bijective (g.appIso V').inv :=
    ConcreteCategory.bijective_of_isIso (g.appIso V').inv
  exact ⟨fun r r' hr => funext fun i => e.1 (congrFun hr i),
    fun r => ⟨fun i => (e.2 (r i)).choose, funext fun i => (e.2 (r i)).choose_spec⟩⟩
end IsVectorBundle
end GroundTheory.Heights₂.Heights.Model
