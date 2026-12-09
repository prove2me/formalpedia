-- Prove2me | solution 1 for GlobalTheory.HTKernel.hodgeTateKernelAtPoint_of_dieudonne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:48.696949+00:00
-- url     : https://prove2.me/submissions/4207ab99-eb1c-4b76-a4ab-5ef09961b099

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCharSurjectiveAndMapRangeAl
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Definitions.hex_fb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelReductionHoldsStatement
import Definitions.hex_ac.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHoldsStatement
import Definitions.hex_f7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosureBis
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialisingOpenExistsStatement
import Definitions.hex_c8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatesIntoHoldsStatement
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianCubeFunctionStatement
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValuesIntegralStatement
import Definitions.hex_d3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingIntegralStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralLocalToFiniteStatement
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTowerStatement
import Definitions.hex_9b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupTateLieStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupOmegaFiniteFreeAndPSqMemDlogSpanStatement
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivGroupTateLieCompatStatement
import Definitions.hex_26.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichPointPropertyStatement
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAnnihilatorStatement
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWEqDimensionStatement
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpanStatement
import Definitions.hex_07.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFinrankOfCokernelStatement
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Theorems.hex_3d.hex_7a.Thm_Formalism_FN_WDiv_exists_eps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_18.Thm_GlobalTheory_HTLat_Point_isEquivariant_alC
import Theorems.hex_63.hex_14.Thm_GlobalTheory_HTLat_pow_pairT
import Theorems.hex_c7.hex_20.Thm_GlobalTheory_HTLat_weilChar_surjective_and_map_range_al
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_bd.Thm_GlobalTheory_PrismModel_isPrimitiveSystem_of_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1a.hex_39.Thm_GlobalTheory_T_cube_values_integral
import Theorems.hex_f3.hex_73.Thm_GlobalTheory_T_eigen_finrank_of_cokernel
import Theorems.hex_aa.hex_e7.Thm_GlobalTheory_T_exists_pdiv_group_tate_lie
import Theorems.hex_72.hex_ee.Thm_GlobalTheory_T_exists_polarization_torsion_tower
import Theorems.hex_1e.hex_24.Thm_GlobalTheory_T_finrank_W_eq_dimension
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_T_hodge_tate_kernel_annihilator
import Theorems.hex_8e.hex_38.Thm_GlobalTheory_T_hodge_tate_sandwich_point_property
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_T_level_reduction_holds
import Theorems.hex_29.hex_64.Thm_GlobalTheory_T_local_units_holds
import Theorems.hex_37.hex_6c.Thm_GlobalTheory_T_pDivGroup_omega_finite_free_and_p_sq_mem_dlog_span
import Theorems.hex_36.hex_9e.Thm_GlobalTheory_T_pdiv_group_tate_lie_compat
import Theorems.hex_6d.hex_89.Thm_GlobalTheory_T_polarized_abelian_cube_function
import Theorems.hex_32.hex_86.Thm_GlobalTheory_T_special_fibre_not_in_closure
import Theorems.hex_38.hex_d2.Thm_GlobalTheory_T_tate_torus_le_lie_span
import Theorems.hex_31.hex_b6.Thm_GlobalTheory_T_translates_into_holds
import Theorems.hex_06.hex_4b.Thm_GlobalTheory_T_trivialising_open_exists
import Theorems.hex_9c.hex_10.Thm_GlobalTheory_T_weil_integral_local_to_finite
import Theorems.hex_20.hex_5a.Thm_GlobalTheory_T_weil_pairing_integral
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_7a.hex_84.Thm_P2M_GlobalTheory_DieudonneSandwich_hodgeTateSandwich_of_prismaticDieudonne__5ca013f64d4b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HTKernel
namespace GlobalTheory.HTKernel
theorem _root_.solution (h : GlobalTheory.Published.PrismaticDieudonneHodge) :
    GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint := by
  intro p _ C _ _ _ v O _ _ _ _ _ _ _ Λ _ _ P
  have hv := P.integers
  haveI : IsDomain O := hv.hom_inj.isDomain (algebraMap O C)
  obtain ⟨ε, hε₁⟩ := ReciprocityTheory.PGsh.exists_eps (p := p) C _ O hv
  have hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε := GlobalTheory.PrismModel.isPrimitiveSystem_of_one hε₁
  have hS := GlobalTheory.DieudonneSandwich.hodgeTateSandwich_of_prismaticDieudonne₂ h p C v O hv ε hε
  obtain ⟨G, e, l, c, ζ, tw, h1, h2, h3, h4, h5⟩ := GlobalTheory.T.exists_pdiv_group_tate_lie p C v O Λ P
  obtain ⟨hf, hfr, hb⟩ := GlobalTheory.T.pDivGroup_omega_finite_free_and_p_sq_mem_dlog_span p C v O ε hε hv hS G
  have hcok : CokernelBound P := GlobalTheory.T.pdiv_group_tate_lie_compat p C v O Λ P G e l c ζ h1 h2 h3 hf hfr hb
  have hint : WeilIntegralFinite P := GlobalTheory.T.weil_integral_local_to_finite p C v O Λ P (GlobalTheory.T.weil_pairing_integral p C v O Λ P (GlobalTheory.T.polarized_abelian_cube_function C P.A)
    (GlobalTheory.T.trivialising_open_exists p C v O Λ P (GlobalTheory.T.special_fibre_not_in_closure p C v O hv)) (GlobalTheory.T.translates_into_holds p C v O Λ P)
    (GlobalTheory.T.cube_values_integral p C v O Λ P (GlobalTheory.T.local_units_holds p C v O hv)))
  obtain ⟨φ, hφ⟩ := GlobalTheory.T.exists_polarization_torsion_tower p C v O Λ P hint G tw
  have hiso := GlobalTheory.T.hodge_tate_sandwich_point_property p C v O Λ P ε hε hS G e l c ζ φ h1 h2 h3 fun s s' => muRoot_ext fun n =>
    hv.hom_inj (by
      rw [hφ, muRoot_smul, map_pow, h5, ← h4, ← h4, ← pow_pairT P.A P.eps, Units.val_pow_eq_pow_val])
  obtain ⟨horth, hrank⟩ := GlobalTheory.T.hodge_tate_kernel_annihilator p C v O Λ P
  have hdim := GlobalTheory.T.finrank_W_eq_dimension p C v O Λ P hcok
  have hle : Submodule.span C (Set.range P.bLie) ≤ P.W :=
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact (hiso x).1)
  have hW : P.W = Submodule.span C (Set.range P.bLie) :=
    (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  refine ⟨GlobalTheory.T.level_reduction_holds p C v O Λ P, (weilChar_surjective_and_map_range_al p C v O Λ P).1, hcok, hdim,
    fun a x hx => ?_, hW ▸ GlobalTheory.T.tate_torus_le_lie_span p C v O Λ P, ?_, fun x => ?_, GlobalTheory.T.eigen_finrank_of_cokernel p C v O Λ P hcok hW, hW⟩
  · change P.alC _ = 0
    rw [P.isEquivariant_alC a x, show P.alC x = 0 from hx, map_zero]
  · rw [hW]
    exact Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact (hiso x).2)
  · rw [horth, ← hW]
end GlobalTheory.HTKernel
