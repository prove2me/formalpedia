-- Prove2me | solution 1 for GlobalTheory.Published.SemiAbelianHomExtension.Edge.not_concl_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:38:58.402181+00:00
-- url     : https://prove2.me/submissions/81053076-e051-4c9f-9400-f6dc1a01d0c1

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
import Theorems.hex_03.hex_76.Thm_GlobalTheory_splitTorus_properties
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianHomExtension GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique
namespace GlobalTheory.Published.SemiAbelianHomExtension.Edge
theorem _root_.solution : ¬ Concl (⊥ : (Sp ℤ).Opens) (Gm (Sp ℤ)) (Gm (Sp ℤ)) := by
  intro h
  obtain ⟨F, -, hu⟩ := h (𝟙 _) inferInstance
  have h₁ := hu (𝟙 _) ⟨inferInstance, CategoryTheory.Functor.map_id _ _⟩
  have he : IsEmpty ((Over.pullback (⊥ : (Sp ℤ).Opens).ι).obj (Gm (Sp ℤ))).left :=
    ⟨fun x => (((Over.pullback (⊥ : (Sp ℤ).Opens).ι).obj (Gm (Sp ℤ))).hom x).2⟩
  have h₂ := hu 1 ⟨by rw [Hom.one_def]; infer_instance,
    Over.OverMorphism.ext ((isInitialOfIsEmpty).hom_ext _ _)⟩
  exact ((GlobalTheory.splitTorus_properties (Sp ℤ)).1 (ULift.{0} ℤ)).2.2.2.2.2.2.2.2.2.1 inferInstance inferInstance
    (h₁.trans h₂.symm)
end GlobalTheory.Published.SemiAbelianHomExtension.Edge
