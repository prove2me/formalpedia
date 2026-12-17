-- Prove2me | solution 1 for GlobalTheory.AmpleGenericLocal.exists_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:00.421638+00:00
-- url     : https://prove2.me/submissions/5c9b8cb5-218c-4fd1-a741-3ed9fa708e89

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_55.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecNeZeroOfLbIso
import Definitions.hex_9e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionsCoverCubeEffectiveAbelianVariety
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfCubeDivGeneratedField
import Definitions.hex_80.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecRelAmplePowDivNeZero
import Definitions.hex_68.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionNeZeroFibreOfGenericSection
import Definitions.hex_2d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeOfExistsRelAmple
import Definitions.hex_82.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelAmpleOfAffineOpenMeetsFibres
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_49.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleOfAmpleOnClosedSubschemeLocalBase
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_03.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfGenericFibreNormalLocalDomain
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_af.hex_a4.Thm_GlobalTheory_ProjNormal_exists_relAmple_of_affine
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpleGenericLocal
namespace GlobalTheory.AmpleGenericLocal
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
    [IsIntegrallyClosed O] (A : Over (Sp O)) [GrpObj A] (hA : IsAbelianScheme A) :
    ∃ L : LB A.left, L.IsLB ∧ Out.RelAmple A L := by
  obtain ⟨V, hV, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := eSec A (IsLocalRing.closedPoint O : Sp O)) trivial
  refine GlobalTheory.ProjNormal.exists_relAmple_of_affine O A hA V hV fun s => ⟨eSec A s, ?_, ?_⟩
  · exact ((IsLocalRing.specializes_closedPoint (R := O) s).map (eSec A).continuous).mem_open V.isOpen hmem
  · rw [← Scheme.Hom.comp_apply, show eSec A ≫ A.hom = 𝟙 _ from Over.w η[A]]
    rfl
end GlobalTheory.AmpleGenericLocal
