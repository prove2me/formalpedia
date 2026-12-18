-- Prove2me | solution 1 for GlobalTheory.CorankTriple.exists_genIso_ofGeneric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:54:59.097659+00:00
-- url     : https://prove2.me/submissions/d4688e97-9ded-4be0-ad73-542d46dc6026

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedGraphClosure
import Definitions.hex_66.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismSubbundleLift
import Definitions.hex_09.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeightsStatement
import Definitions.hex_45.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMapExtendsAfterScaling
import Definitions.hex_bb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMapExtendsAfterScalingStatement
import Definitions.hex_d7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleMapDeterminedGenericStatement
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubspaceMapExtendsStatement
import Definitions.hex_48.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsosSubbundleModification
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_0e.hex_64.Thm_GlobalTheory_CorankPair_comp_eq_smul
import Theorems.hex_13.hex_e6.Thm_GlobalTheory_CorankPair_final_eq
import Theorems.hex_27.hex_5d.Thm_GlobalTheory_CorankPair_genRes_pullback_map
import Theorems.hex_91.hex_64.Thm_GlobalTheory_CorankPair_stalk_smul
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_LogDR_IsNabla_smul
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_60.hex_08.Thm_GlobalTheory_PolFan_IsFine_smul
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b7.hex_80.Thm_GlobalTheory_T_generic_subspace_map_extends
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory GlobalTheory.CorankTriple
open TopologicalSpace ReciprocityTheory.ChartRestriction.G GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier
open GlobalTheory.TrueGeo.SmallSec (fnMap fnMap_fnOf)
open GlobalTheory.CorankPair (genRes_pullback_map comp_eq_smul final_eq stalk_smul)
namespace GlobalTheory.CorankTriple
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Z : GlobalTheory.Vert.Model O} {F F' : Z.X.Modules} (φ : Z.GenIso F F') (uf : F ⟶ F') (u₂f : F' ⟶ F) (g g₂ : O)
    (hg : g ≠ 0) (hg₂ : g₂ ≠ 0) (hu : Z.genRes.map uf = φ.hom ≫ Z.genRes.map (smulHom F' (Z.const g)))
    (huu₂ : uf ≫ u₂f = smulHom _ (Z.const g) ≫ smulHom _ (Z.const g₂))
    (hu₂u : u₂f ≫ uf = smulHom _ (Z.const g₂) ≫ smulHom _ (Z.const g))
    (M : Submodule Z.X.functionField (genStalk F)) (M' : Submodule Z.X.functionField (genStalk F'))
    (h₁ : ∀ t ∈ M, stalkLinear uf (genericPoint Z.X) t ∈ M')
    (h₂ : ∀ t ∈ M', stalkLinear u₂f (genericPoint Z.X) t ∈ M) :
    ∃ ψ : Z.GenIso (Sub.ofGeneric M).toMod (Sub.ofGeneric M').toMod,
      ψ.hom ≫ Z.genRes.map (Sub.ofGeneric M').incl = Z.genRes.map (Sub.ofGeneric M).incl ≫ φ.hom := by
  obtain ⟨v, hv⟩ := GlobalTheory.T.generic_subspace_map_extends Z.X _ _ uf M M' h₁
  obtain ⟨v₂, hv₂⟩ := GlobalTheory.T.generic_subspace_map_extends Z.X _ _ u₂f M' M h₂
  have hvv₂ : v ≫ v₂ = smulHom _ (Z.const g) ≫ smulHom _ (Z.const g₂) :=
    comp_eq_smul (Sub.ofGeneric M).incl (Sub.ofGeneric M').incl v v₂ uf u₂f _ _ hv hv₂ huu₂
  have hv₂v : v₂ ≫ v = smulHom _ (Z.const g₂) ≫ smulHom _ (Z.const g) :=
    comp_eq_smul (Sub.ofGeneric M').incl (Sub.ofGeneric M).incl v₂ v u₂f uf _ _ hv₂ hv hu₂u
  have : IsIso (Z.genRes.map v) := by
    have := GlobalTheory.Vert.Model.isIso_genRes_map_smulHom (Sub.ofGeneric M).toMod hg
    have := GlobalTheory.Vert.Model.isIso_genRes_map_smulHom (Sub.ofGeneric M).toMod hg₂
    have := GlobalTheory.Vert.Model.isIso_genRes_map_smulHom (Sub.ofGeneric M').toMod hg
    have := GlobalTheory.Vert.Model.isIso_genRes_map_smulHom (Sub.ofGeneric M').toMod hg₂
    have h₁ : IsIso (Z.genRes.map v ≫ Z.genRes.map v₂) := by
      rw [← Functor.map_comp, hvv₂, Functor.map_comp]; infer_instance
    have h₂ : IsIso (Z.genRes.map v₂ ≫ Z.genRes.map v) := by
      rw [← Functor.map_comp, hv₂v, Functor.map_comp]; infer_instance
    have : Mono (Z.genRes.map v) := mono_of_mono _ (Z.genRes.map v₂)
    have : Epi (Z.genRes.map v) := epi_of_epi (Z.genRes.map v₂) _
    exact isIso_of_mono_of_epi _
  exact ⟨asIso (Z.genRes.map v) ≪≫ GlobalTheory.Vert.Model.GenIso.smul _ g hg,
    final_eq (Sub.ofGeneric M).incl (Sub.ofGeneric M').incl v uf φ g hg hv hu⟩
end GlobalTheory.CorankTriple
