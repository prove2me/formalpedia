-- Prove2me | solution 1 for GlobalTheory.ZJ.exists_extension_with_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:43.117352+00:00
-- url     : https://prove2.me/submissions/5fb4e889-cb26-4e76-a1d9-c3aa991e23da

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EtaleMulNAndIsOpenOmOfIsSemiAbelian
import Definitions.hex_47.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVarietyStatement
import Definitions.hex_ab.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormsOfTestsStatement
import Definitions.hex_1d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTwoGoodSectionsNearClosedPointStatement
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_da.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibresStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleExtensionThetaSectionSemiAbelian
import Theorems.hex_2a.hex_bc.Thm_GlobalTheory_T_baseChangeTest_of_surjective_mul_abelianVariety
import Theorems.hex_95.hex_1a.Thm_GlobalTheory_T_companionTheory_om_of_tests_torsionSections
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_T_exists_norms_of_tests
import Theorems.hex_4f.hex_a1.Thm_GlobalTheory_ZJ_Core_exists_gen_normOne
import Theorems.hex_07.hex_a0.Thm_GlobalTheory_ZJ_core_basic
import Theorems.hex_eb.hex_e6.Thm_GlobalTheory_ZJ_etale_mulN_and_isOpen_om_of_isSemiAbelian
import Theorems.hex_aa.hex_a9.Thm_GlobalTheory_exists_lineBundle_of_normOne_generators
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth
import Theorems.hex_79.hex_d7.Thm_P2M_GlobalTheory_T_exists_local_section_ne_zero_on_fibres__0f8d297b59b4
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
theorem _root_.solution : Semi.extend_existsSt.{0} → Out.MulNSt → (∀ (K : Type) [Field K] [IsAlgClosed K] (B : Over (Sp K)) [GrpObj B], IsAbelianScheme B → ∀ n : ℕ, (n : K) ≠ 0 → Surjective (mulN B n).left) → ∀ (C : Core) (L : C.Law) (T : C.Theta) (n : ℕ), letI := L.grp; letI := L.comm; IsSemiAbelian C.GG → C.HasTests → C.TorsSec n → T.Few n → ∃ M : LB C.G.toScheme, M.IsLB ∧ LBIso (M.pull C.a) T.L.L ∧ ∀ z : C.Z, ∃ (N : C.Z.Opens) (σ : LB.Sec (M.pull (C.GG.hom ⁻¹ᵁ N).ι)), z ∈ N ∧ ∀ z' ∈ N, ∃ x ∈ Out.nonzeroLocus σ, C.GG.hom ((C.GG.hom ⁻¹ᵁ N).ι x) = z' := by
  intro hE hM hS C L T n hG hT hTors hFew
  have hB : T.BTest L := GlobalTheory.T.baseChangeTest_of_surjective_mul_abelianVariety hS C L T
  have hO : IsOpen (T.Om L) := (GlobalTheory.ZJ.etale_mulN_and_isOpen_om_of_isSemiAbelian C L T hG hM).2
  obtain ⟨ν, hν⟩ := GlobalTheory.T.exists_norms_of_tests hE C L T hT hB
  have h6 : L.CompanionTheory (T.Om L) := GlobalTheory.T.companionTheory_om_of_tests_torsionSections hE C L T n hT hB hTors hFew
  have hγ := GlobalTheory.ZJ.Core.exists_gen_normOne C L T (T.Om L) ν hO hν h6
  obtain ⟨-, hlft, -, hint, hflat, -, hop, -⟩ := core_basic C
  have := C.lft
  have hsm : Smooth C.GG.hom := by
    have := L.smooth
    exact SmoothOfRelativeDimension.smooth C.g _
  have hN : Geo.Tor.IsNormalScheme C.G.toScheme := fun x =>
    GlobalTheory.forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth C.GG.hom C.normal x
  have hlft' : LocallyOfFiniteType (C.GG.hom ≫ C.π) := inferInstance
  exact GlobalTheory.T.exists_local_section_ne_zero_on_fibres' C L T (T.Om L) ν hO hν h6
    (@GlobalTheory.exists_lineBundle_of_normOne_generators C.G.toScheme C.A.left hint (C.GG.hom ≫ C.π) hflat hlft' hN C.a hop T.L.L T.L.isLB ν hν.isNrm hγ)
end GlobalTheory.ZJ
