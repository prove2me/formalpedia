-- Prove2me | solution 1 for GlobalTheory.Mum.SecEmb.emb_of_secs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:20:40.819507+00:00
-- url     : https://prove2.me/submissions/6a238a8a-532e-459a-b5a7-913ea11bbe0b

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendFiniteModif
import Definitions.hex_fd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailFurther
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_29.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceOfSmoothFieldOfConnectedSpace
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupNonzeroLocusEmbH
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitRedCover
import Definitions.hex_0c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEmbHOfClosed
import Definitions.hex_f3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToProjSecPullSecPull
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibrePt
import Definitions.hex_5b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibreThetaEmbeddingOfSections
import Theorems.hex_64.hex_9f.Thm_GlobalTheory_Mum_SecEmb_geometricallyIrreducible_of_smooth
import Theorems.hex_35.hex_53.Thm_GlobalTheory_Mum_SecEmb_agree_pull
import Theorems.hex_46.hex_02.Thm_GlobalTheory_Mum_SecEmb_traitReg_of_secs
import Theorems.hex_f6.hex_a8.Thm_GlobalTheory_Mum_SecEmb_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3c.hex_68.Thm_GlobalTheory_AbelianLocusNormalisation_exists_pull
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_AmpPull_exists_pull
import Theorems.hex_25.hex_44.Thm_GlobalTheory_BaseExpansionExists_exists_pull
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_ClosedPts_exists_pull
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_64.hex_d6.Thm_GlobalTheory_EndAlg_exists_pull
import Theorems.hex_28.hex_88.Thm_GlobalTheory_Ex_Mono_exists_pull
import Theorems.hex_50.hex_83.Thm_GlobalTheory_FamInt_exists_pull
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_8e.hex_d8.Thm_GlobalTheory_FamilyModel_exists_pull
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_FrameGen_exists_pull
import Theorems.hex_34.hex_33.Thm_GlobalTheory_FramePull_exists_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_Frames_NonzeroGenerates_exists_pull
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_GBasis_exists_pull
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_GenericFibreSections_exists_pull
import Theorems.hex_c3.hex_20.Thm_GlobalTheory_IsAffineQuotient_quasiCompact
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_e0.hex_01.Thm_GlobalTheory_ModelJoin_exists_pull
import Theorems.hex_67.hex_ff.Thm_GlobalTheory_ModelSum_exists_pull
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_Models_Inhab_exists_pull
import Theorems.hex_03.hex_04.Thm_GlobalTheory_ModuliChart_exists_pull
import Theorems.hex_a7.hex_81.Thm_GlobalTheory_Mum_LabCover_exists_pull
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_Mum_extend_finiteModif
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_NormMulUniv_exists_pull
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_PushInv_exists_pull
import Theorems.hex_09.hex_40.Thm_GlobalTheory_Retract_quasiCompact
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_RigidSections_exists_pull
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_SS_OrdMono_exists_pull
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_94.hex_24.Thm_GlobalTheory_Serre_IsTensor_quasiCompact
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_63.hex_e1.Thm_GlobalTheory_SpreadSec_exists_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_TorsionQk_exists_pull
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_UT_EndBaseChange_exists_pull
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_21.hex_56.Thm_GlobalTheory_UnitSec_exists_pull
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_10.hex_34.Thm_GlobalTheory_ZH_SeriesAtPoint_exists_pull
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_75.hex_d4.Thm_GlobalTheory_ZH_TwSec_exists_pull
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.SecEmb
namespace GlobalTheory.Mum.SecEmb
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R))
    (C : LabCover D), Nonempty (Secs C.toModif C.G C.P.L.L C.α) → ∃ (C' : LabCover D) (E : Emb C'.π C'.G), E.Theta C'.P.L.L := by
  intro R _ _ _ hR D C ⟨Sc⟩
  have hR' := hR
  obtain ⟨⟨hN, -, -, -⟩, hc⟩ := hR'
  have hsemi := C.semi
  obtain ⟨hs, hθ⟩ := traitReg_of_secs C.toModif C.G C.P.L.L C.α Sc
  obtain ⟨M', h, -, hgp, hπ, hσ⟩ := GlobalTheory.Mum.extend_finiteModif R C.toModif C.G hsemi.smooth hsemi.quasiCompact
    (GlobalTheory.Mum.SecEmb.geometricallyIrreducible_of_smooth _ hsemi.smooth hsemi.geomConnected) C.P.L.L C.P.L.isLB C.A.A.left C.α C.A.A.hom C.α_cart.1
    (Option (Fin (Sc.N + 1))) (fun o => o.elim 1 (fun _ => Sc.k))
    (Option.rec (motive := fun o => SecK C.P.L.L C.α (o.elim 1 (fun _ => Sc.k))) Sc.θ Sc.s)
    (by rintro (_ | i); exacts [hθ, hs i])
  obtain ⟨C', eS, β, hπ', hpb, hL⟩ := GlobalTheory.Mum.LabCover.exists_pull R D C M' h hgp hπ
  have hw : β ≫ C.G.hom = (C'.G.hom ≫ eS.hom) ≫ h := by rw [Category.assoc]; exact hpb.1.w
  refine ⟨C', core R hR D C C' Sc (eS.hom ≫ h) β (by rw [Category.assoc, hπ, hπ']) hpb hL ?_ ?_⟩
  · intro i
    obtain ⟨σ, hσi⟩ := hσ (some i)
    obtain ⟨σ', h'⟩ := agree_pull C.P.L.L (pullback.lift β (C'.G.hom ≫ eS.hom) hw) (pullback.lift_fst _ _ _) σ
    exact ⟨σ', h' _ hσi⟩
  · obtain ⟨σ, hσi⟩ := hσ none
    obtain ⟨σ', h'⟩ := agree_pull C.P.L.L (pullback.lift β (C'.G.hom ≫ eS.hom) hw) (pullback.lift_fst _ _ _) σ
    exact ⟨σ', h' _ hσi⟩
end GlobalTheory.Mum.SecEmb
