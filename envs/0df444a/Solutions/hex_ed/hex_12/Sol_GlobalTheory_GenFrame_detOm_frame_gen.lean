-- Prove2me | solution 1 for GlobalTheory.GenFrame.detOm_frame_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:34:26.935199+00:00
-- url     : https://prove2.me/submissions/9fe8d422-6ad5-4596-8e16-a122f67cf4ae

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_c4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmpStOfSabExtNormalSt
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SabExtNormalStOfHomExtNormalSt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFiberNormalReduced
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleInvertibleSectionsLocal
import Theorems.hex_1a.hex_99.Thm_GlobalTheory_GenFrame_isUnit_frame
import Theorems.hex_13.hex_0b.Thm_GlobalTheory_GenFrame_frame_mem
import Theorems.hex_e0.hex_58.Thm_GlobalTheory_GenFrame_tanPull_genB
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_GenFibre_gen_normal_reduced_noetherian
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_9f.hex_ec.Thm_GlobalTheory_PolFin_tanPull_tanEquiv
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_7c.hex_59.Thm_GlobalTheory_TorRef_cmpSt_of_sabExtNormalSt
import Theorems.hex_51.hex_be.Thm_GlobalTheory_TorRef_sabExtNormalSt_of_homExtNormalSt
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_5d.hex_dc.Thm_GlobalTheory_exists_affine_lieBasis_baseChange
import Theorems.hex_0f.hex_7f.Thm_GlobalTheory_homExtNormal
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
noncomputable section
open GlobalTheory GlobalTheory.GenFrame
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.FlagMod GlobalTheory.Reg
open GlobalTheory.PolFin (tanEquiv tanPull_tanEquiv)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GenFrame
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (X : GMod Xo c) (Y : Model Xo c (RingHom.id c.F)) (ρ : gen Y ⟶ gen X),
    Y.jQ ≫ ρ = X.jQ → (GlobalTheory.FlagMod.detOm Y).IsLB → ∀ y : gen Y, ∃ U : (gen X).affineOpens, ρ y ∈ U.1 ∧
      ∃ e ∈ secOn ((GlobalTheory.FlagMod.detOm Y).pull (genι Y)) (ρ ⁻¹ᵁ U.1), ∀ i, IsUnit (e i) := by
  intro E _ _ _ H D l Xo c X Y ρ hρ _ y
  have hN := (GlobalTheory.GenFibre.gen_normal_reduced_noetherian E H D l Xo c Y).1
  obtain ⟨t₀, n₁, n₂, -⟩ := cmpSt_of_sabExtNormalSt (sabExtNormalSt_of_homExtNormalSt GlobalTheory.homExtNormal)
    E H D l Xo c _ _ _ _ X Y ρ hρ hN
  haveI : Smooth X.t.G.hom := X.t.semi.smooth
  obtain ⟨U', hU', hyU', -, n, v₀, hv⟩ :=
    GlobalTheory.exists_affine_lieBasis_baseChange X.X X.t.G (genι X (ρ y)) ⊤ trivial
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUU'⟩ := (gen X).isBasis_affineOpens.exists_subset_of_mem_open
    (show ρ y ∈ ((genι X ⁻¹ᵁ U' : (gen X).Opens) : Set (gen X)) from hyU') (genι X ⁻¹ᵁ U').isOpen
  have hVU : ρ ⁻¹ᵁ U ≤ (ρ ≫ genι X) ⁻¹ᵁ U' := fun r hr => hUU' hr
  have := GlobalTheory.ThetaDescent.isProper_of_isProjOver X.proj
  have hA : ∀ M : MChart Y, IsAffineOpen (genι Y ⁻¹ᵁ M.U ⊓ ρ ⁻¹ᵁ U) := fun M =>
    GlobalTheory.PolFin.isAffineOpen_inf_preimage (genStr X) ρ hU (M.hU.preimage (genι Y))
  exact ⟨⟨U, hU⟩, hyU, frame (genB n₁ n₂ hU' v₀ hv hVU) hA, frame_mem _ (tanPull_genB n₁ n₂ hU' v₀ hv hVU) hA,
    isUnit_frame _ hA⟩
end GlobalTheory.GenFrame
