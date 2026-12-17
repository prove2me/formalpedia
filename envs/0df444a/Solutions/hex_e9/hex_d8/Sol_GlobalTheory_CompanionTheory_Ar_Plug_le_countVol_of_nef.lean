-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.le_countVol_of_nef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:11:13.987252+00:00
-- url     : https://prove2.me/submissions/ecdb0d8b-fa0e-4eb0-b27d-5352c2372d66

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_5b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightThresholdLimitCoefficientsStatement
import Definitions.hex_21.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianLineShiftPropertiesStatement
import Definitions.hex_81.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ShiftHEqTensorConstLine
import Definitions.hex_6b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBoundStatement
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_4f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionWeightBound
import Theorems.hex_03.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Plug_arithmeticVolume_div_le_countingVolume
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_de.hex_d2.Thm_GlobalTheory_Adelic_projSys_birational
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_c3.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Small_selfInt_shiftH
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_36.hex_81.Thm_GlobalTheory_ShFam_IsHodgeFrame_conj
import Theorems.hex_d7.hex_7a.Thm_GlobalTheory_T_hermitian_line_shift_properties
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
namespace GlobalTheory.CompanionTheory.Ar.Plug
theorem _root_.solution {Ψ : Type} [Fintype Ψ] {N : ℕ} (h6 : BirationalPullbackPushforwardFormula) (RM : Top.RootModel Ψ N)
    (hD : 1 ≤ Top.dimFl Ψ N) (II : IntersectionSystem) (hII : IsIntersectionSystem II) (A : HermLine RM.ι)
    (hA : Small.IsNefH (mCoordIdeal RM.y) A) (κ : ℝ) (r : ℕ) (hr : 0 < r) (m : ℕ → ℕ∞)
    (hcount : ∀ τ, ((Nat.card {s : chartLatNm RM.y A.a τ //
      IsSmallH (mCoordIdeal RM.y) RM.y (Small.shiftH A κ) τ (s : RM.Ω)} : ℕ) : ℕ∞) ≤ m (8 * (r * τ))) :
    ENNReal.ofReal ((II RM.K RM.ι (mCoordIdeal RM.y) (Top.dimFl Ψ N + 1) (fun _ => A) +
        ((Top.dimFl Ψ N : ℝ) + 1) * κ * geomDeg (mCoordIdeal RM.y) A (Top.dimFl Ψ N)) /
        (((Top.dimFl Ψ N : ℝ) + 1) * RM.δ * ((8 * r : ℕ) : ℝ) ^ (Top.dimFl Ψ N + 1))) ≤
      GlobalTheory.CompHt.countVol (Top.dimFl Ψ N) RM.δ 8 m := by
  have hNs := (GlobalTheory.T.hermitian_line_shift_properties RM.K RM.ι (mCoordIdeal RM.y) A κ 1).2.1 hA
  obtain ⟨P1, hP1, hsp⟩ := hNs.semipos
  have h := h6 RM.K RM.ι RM.Ω RM.y (Top.dimFl Ψ N) (Small.shiftH A κ) P1 II hD hII RM.arith RM.birational hP1 hsp
    hNs.nef hNs.conj
  have hsm : IsSmoothHerm A := by
    obtain ⟨_, _, h'⟩ := hA.semipos
    exact h'.1
  rw [Small.selfInt_shiftH RM.K RM.ι (mCoordIdeal RM.y) (Top.dimFl Ψ N) A κ II hII RM.arith hsm] at h
  have hδ : (0 : ℝ) < RM.δ := by exact_mod_cast RM.δ_pos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hden : (0 : ℝ) ≤ ((Top.dimFl Ψ N : ℝ) + 1) * RM.δ * ((8 * r : ℕ) : ℝ) ^ (Top.dimFl Ψ N + 1) := by
    push_cast; positivity
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h hden)).trans ?_
  exact arithmeticVolume_div_le_countingVolume _ _ (Top.dimFl Ψ N) RM.δ r m RM.δ_pos hr hcount
end GlobalTheory.CompanionTheory.Ar.Plug
