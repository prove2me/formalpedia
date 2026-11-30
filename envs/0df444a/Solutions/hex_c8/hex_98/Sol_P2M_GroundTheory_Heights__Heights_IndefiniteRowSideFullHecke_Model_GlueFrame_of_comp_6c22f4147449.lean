-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_of_comp_6c22f4147449
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:23.045527+00:00
-- url     : https://prove2.me/submissions/4f84a8bc-ae4e-4fb3-947b-796dd668caa6

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
import Theorems.hex_84.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pbSquare_comp_19ed1416e0b9
import Theorems.hex_06.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pullback_comp_map_dff8a1e31551

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {X : Scheme.{0}} {ι : Type} (U : X.Opens) (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace GlueFrame
theorem _root_.solution {G₁ G₂ : Scheme.{0}} (ψ : G₁ ⟶ G₂)
    [(Scheme.Modules.pullback ψ).Faithful] (t : G₂ ⟶ U) (r : ∀ p, G₂ ⟶ Xp p)
    (h : ∀ p, t ≫ U.ι = r p ≫ q p) (h₁ : ∀ p, (ψ ≫ t) ≫ U.ι = (ψ ≫ r p) ≫ q p)
    (H : GlueFrame U Xp q (ψ ≫ t) (fun p => ψ ≫ r p) h₁) : GlueFrame U Xp q t r h := by
  intro E₀ Ep h0 hp γ
  obtain ⟨E, hE, α, β, hc⟩ := H E₀ Ep h0 hp (fun p =>
    ((Scheme.Modules.pullbackComp ψ (r p)).app (Ep p)).symm ≪≫
      (Scheme.Modules.pullback ψ).mapIso (γ p) ≪≫ (Scheme.Modules.pullbackComp ψ t).app E₀)
  refine ⟨E, hE, α, β, fun p => (Scheme.Modules.pullback ψ).map_injective ?_⟩
  have hp' := hc p
  rw [pbSquare_comp ψ t U.ι (r p) (q p) (h p), pullback_comp_map, pullback_comp_map] at hp'
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_app_assoc] at hp'
  rw [← cancel_epi ((Scheme.Modules.pullbackComp ψ t).inv.app _),
    ← cancel_mono ((Scheme.Modules.pullbackComp ψ t).hom.app _)]
  simpa only [Functor.map_comp, Category.assoc] using hp'
end GlueFrame
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
