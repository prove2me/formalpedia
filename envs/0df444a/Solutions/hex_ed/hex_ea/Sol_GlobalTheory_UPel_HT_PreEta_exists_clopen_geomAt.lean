-- Prove2me | solution 1 for GlobalTheory.UPel.HT.PreEta.exists_clopen_geomAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:09:32.644019+00:00
-- url     : https://prove2.me/submissions/23f37f94-58ad-498c-9284-3b9cf404fd42

import Mathlib
import Definitions.hex_aa.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaLin
import Definitions.hex_7d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportAlg
import Definitions.hex_58.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenOfSpecializesIff
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_9b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomPointsFactorHenselianOfSpecializes
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeTorsionPointsRestrictBijectiveStatement
import Definitions.hex_5b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootsOfUnityMapBijectiveOfHenselian
import Definitions.hex_98.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsRootLocal
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_2d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeOfExistsRelAmple
import Definitions.hex_c7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStrOfTrivTheta
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_ExistsGenTransfer
import Definitions.hex_b6.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullGenLBIsGen
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_f2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomAtIffOfSpecializes
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_UPel_HT_LevelClopen_geomAt_iff_of_specializes
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_92.hex_1e.Thm_GlobalTheory_FinEt_exists_algClosed_point
import Theorems.hex_03.hex_a5.Thm_GlobalTheory_SpecGenClopen_isClopen_of_specializes_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_8a.hex_e3.Thm_GlobalTheory_ZM_IsGaloisCover_exists_algClosed_point
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open LevelClopen
namespace GlobalTheory.UPel.HT
namespace PreEta
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R]
    (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp R)
    (o : PreEta b N s), ∃ U : S.Opens, IsClosed (U : Set S) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k]
    (x : Sp k ⟶ S), (Set.range x.base ⊆ (U : Set S) ↔ o.GeomAt k x) := by
  intro p _ D R _ b N hN3 hNp S _ s o
  have hN : 0 < N := by omega
  let U : Set S := {z | ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : Sp k ⟶ S),
    z ∈ Set.range x.base ∧ o.GeomAt k x}
  have hclo : IsClopen U := by
    refine GlobalTheory.SpecGenClopen.isClopen_of_specializes_iff S U fun z w hzw => ?_
    constructor
    · rintro ⟨k, _, _, x, ⟨u, hu⟩, hG⟩
      obtain ⟨k', _, _, x', hx'⟩ := GlobalTheory.FinEt.exists_algClosed_point S w
      obtain ⟨u', hu'⟩ : w ∈ Set.range x'.base := by rw [show Set.range x'.base = {w} from hx']; rfl
      refine ⟨k', inferInstance, inferInstance, x', ⟨u', hu'⟩,
        (geomAt_iff_of_specializes hN hNp o x' x u' u ?_).2 hG⟩
      rw [hu, hu']
      exact hzw
    · rintro ⟨k, _, _, x, ⟨u, hu⟩, hG⟩
      obtain ⟨k', _, _, x', hx'⟩ := GlobalTheory.FinEt.exists_algClosed_point S z
      obtain ⟨u', hu'⟩ : z ∈ Set.range x'.base := by rw [show Set.range x'.base = {z} from hx']; rfl
      refine ⟨k', inferInstance, inferInstance, x', ⟨u', hu'⟩,
        (geomAt_iff_of_specializes hN hNp o x x' u u' ?_).1 hG⟩
      rw [hu, hu']
      exact hzw
  refine ⟨⟨U, hclo.isOpen⟩, hclo.isClosed, fun k _ _ x => ⟨fun hx => ?_,
    fun hG z hz => ⟨k, inferInstance, inferInstance, x, hz, hG⟩⟩⟩
  let pt : Sp k := (⊥ : PrimeSpectrum k)
  obtain ⟨k', _, _, x', ⟨u', hu'⟩, hG'⟩ := hx ⟨pt, rfl⟩
  exact (geomAt_iff_of_specializes hN hNp o x x' pt u' (hu' ▸ specializes_rfl)).2 hG'
end PreEta
end GlobalTheory.UPel.HT
