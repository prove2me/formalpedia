-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.exists_eig_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:55:04.24583+00:00
-- url     : https://prove2.me/submissions/eee0480c-0506-4c18-bcf5-c3f5329ceb99

import Mathlib
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Definitions.hex_21.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IrrSub
import Definitions.hex_fd.hex_9e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AddChar
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_9d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasisStatement
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_03.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_NormEqOneOfUnitarisable
import Theorems.hex_c0.hex_22.Thm_PositivityTheory_RgUd_Prod_Asm_norm_eq_one_of_unitarisable
import Theorems.hex_96.hex_ca.Thm_PositivityTheory_RgUd_Prod_Asm_norm_dpow_sc
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_b7.hex_34.Thm_GlobalTheory_CellScalarTwo_scalar_comm
import Theorems.hex_d7.hex_66.Thm_GlobalTheory_CompanionTheory_BZCuspPair_isSmooth_deriv
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_62.hex_45.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_ne_zero
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_5c.hex_26.Thm_GroundTheory_Automorphic_exists_central_character
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf
import Theorems.hex_ce.hex_af.Thm_PositivityTheory_PfBern_Assembly_eq_bot_or_eq_top_of_equiv_twist
import Theorems.hex_aa.hex_92.Thm_PositivityTheory_PfBern_Assembly_isSmooth_sub
import Theorems.hex_e6.hex_b9.Thm_PositivityTheory_PfBern_Assembly_range_ne_bot_ne_top
import Theorems.hex_40.hex_6c.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_left
import Theorems.hex_9e.hex_fe.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_right
import Theorems.hex_e7.hex_01.Thm_PositivityTheory_PfBern_Props1_isSmooth_found_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
open PositivityTheory.PfBern.Assembly (subIncl subProj subProj_subIncl_left subProj_subIncl_right isSmooth_sub
  eq_bot_or_eq_top_of_equiv_twist range_ne_bot_ne_top)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) (hψc : Continuous ψ) (hψ1 : ψ ≠ 1) (hT : DerivTop k) {n j : ℕ}
    (π : GRep k (n + j)) (hj : 1 ≤ j) (hs : IsSmooth π.ρ) (hi : π.ρ.IsIrreducible) (hu : IsUnitarisable π.ρ)
    (htop : Prod.IsTopD ψ π) (x : kˣ) :
    ∃ (v : (derivB ψ j π).V) (c : ℂ), v ≠ 0 ∧ (derivB ψ j π).ρ (Prod.sc n x) v = c • v ∧
      ‖c‖ = nabs k x ^ ((n : ℝ) * ((j : ℝ) - 1) / 2) := by
  obtain ⟨hirr, hunit⟩ := hT ψ hψc hψ1 n j π hj hs hi hu htop.1 htop.2
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hDs : IsSmooth (derivB ψ (j' + 1) π).ρ := GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_deriv ψ j' hs
  have hTs : IsSmooth ((derivB ψ (j' + 1) π).tw ((1 - ((j' + 1 : ℕ) : ℝ)) / 2)).ρ :=
    isSmooth_twist hDs (isSmoothChar_of_isUnram (isUnram_absPow k _)).detChar
  have := hirr
  obtain ⟨c', hc'⟩ := GroundTheory.Automorphic.exists_central_character
    ((PositivityTheory.PfBern.Props1.isSmooth_found_iff _).2 hTs) (z := Prod.sc n x)
    (Submonoid.mem_center_iff.2 fun g => (GlobalTheory.CuspRep.scalar_comm x g).symm)
  have : Nontrivial (derivB ψ (j' + 1) π).V := htop.1
  obtain ⟨v, hv⟩ := exists_ne (0 : (derivB ψ (j' + 1) π).V)
  have h1 := norm_eq_one_of_unitarisable hunit (Prod.sc n x) hv (hc' v)
  set d : ℂ := ((dpow n ((1 - ((j' + 1 : ℕ) : ℝ)) / 2) (Prod.sc n x) : ℂˣ) : ℂ) with hd
  have htw : ((derivB ψ (j' + 1) π).tw ((1 - ((j' + 1 : ℕ) : ℝ)) / 2)).ρ (Prod.sc n x) v =
      d • (derivB ψ (j' + 1) π).ρ (Prod.sc n x) v := rfl
  have hd0 : d ≠ 0 := Units.ne_zero _
  refine ⟨v, d⁻¹ * c', hv, ?_, ?_⟩
  · have hc'' : c' • v = d • (derivB ψ (j' + 1) π).ρ (Prod.sc n x) v := (hc' v).symm.trans htw
    rw [mul_smul, hc'', smul_smul, inv_mul_cancel₀ hd0, one_smul]
  · rw [norm_mul, h1, mul_one, norm_inv, hd, norm_dpow_sc, ← Real.rpow_neg (nabs_pos' k x).le]
    congr 1
    push_cast
    ring
end PositivityTheory.RgUd.Prod.Asm
