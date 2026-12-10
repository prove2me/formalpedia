-- Prove2me | solution 1 for MainStatements.Hodge.Pf.WedgeProjections.pO_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:48:49.510594+00:00
-- url     : https://prove2.me/submissions/2cf243d8-287c-4451-a98c-727b07d81db8

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_ae.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianPullbackLattices_CompositeRestrictionPullInjective
import Definitions.hex_7f.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianWedgeProducts_POOne
import Theorems.hex_23.hex_1d.Thm_MainStatements_Hodge_Pf_WedgeProjections_pO_one
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_be.hex_2d.Thm_MainStatements_Hodge_Pf_AXO_pO_comp
import Theorems.hex_e7.hex_96.Thm_MainStatements_Hodge_Pf_AXO_pO_id
import Theorems.hex_2f.hex_d8.Thm_MainStatements_Hodge_Pf_AXO_pO_spec
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open MainStatements MainStatements.Hodge MainStatements.Hodge.Pf MainStatements.Hodge.Pf.WedgeProjections
variable {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A]
namespace MainStatements.Hodge.Pf.WedgeProjections
theorem _root_.solution (hAx : AxOSt) (g : ℕ) (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) :
    AXO.pO (fst A A * snd A A) = AXO.pO (fst A A) + AXO.pO (snd A A) := by
  have e1 : lift (𝟙 A) (1 : A ⟶ A) ≫ (fst A A * snd A A) = 𝟙 A := by
    rw [Hom.mul_def, ← Category.assoc, comp_lift, lift_fst, lift_snd, ← Hom.mul_def, _root_.mul_one]
  have e2 : lift (1 : A ⟶ A) (𝟙 A) ≫ (fst A A * snd A A) = 𝟙 A := by
    rw [Hom.mul_def, ← Category.assoc, comp_lift, lift_fst, lift_snd, ← Hom.mul_def, _root_.one_mul]
  apply LinearMap.ext
  intro x
  rw [LinearMap.add_apply]
  have hc := hAx R A g hA hg
    (AXO.pO (fst A A * snd A A) x - AXO.pO (fst A A) x - AXO.pO (snd A A) x)
    ((AXO.pO_spec (lift (𝟙 A) (1 : A ⟶ A)) _ _).2 ?_) ((AXO.pO_spec (lift (1 : A ⟶ A) (𝟙 A)) _ _).2 ?_)
  · rw [sub_sub, sub_eq_zero] at hc
    exact hc
  · rw [map_sub, map_sub, ← AXO.pO_comp, ← AXO.pO_comp, ← AXO.pO_comp, e1, lift_fst, lift_snd,
      AXO.pO_id, pO_one A, sub_self, sub_zero]
  · rw [map_sub, map_sub, ← AXO.pO_comp, ← AXO.pO_comp, ← AXO.pO_comp, e2, lift_fst, lift_snd,
      AXO.pO_id, pO_one A, sub_zero, sub_self]
end MainStatements.Hodge.Pf.WedgeProjections
