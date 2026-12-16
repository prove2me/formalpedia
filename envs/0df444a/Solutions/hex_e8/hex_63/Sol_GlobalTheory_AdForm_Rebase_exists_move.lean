-- Prove2me | solution 1 for GlobalTheory.AdForm.Rebase.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:27:58.991286+00:00
-- url     : https://prove2.me/submissions/ed8e3b55-57e7-4b83-8039-3964e95bb8fa

import Mathlib
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Definitions.hex_24.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStepPointOfChartBasePoint
import Definitions.hex_1d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelCharacterRepsOnAdelicUnitaryPointsStatement
import Definitions.hex_dd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicUnitaryLiftOfChartBasePointStatement
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFrames
import Definitions.hex_16.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReadsRename
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_FlagBundle_Mat_mul_inv_rev
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_c5.hex_76.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_LocForm_carries_mul
import Theorems.hex_45.hex_aa.Thm_GlobalTheory_Mem_Col2_ZeroMove_adAt_mul_congr
import Theorems.hex_62.hex_c7.Thm_GlobalTheory_Mem_Col2_ZeroMove_adAt_mul_of_one
import Theorems.hex_0e.hex_ca.Thm_GlobalTheory_Mem_Col2_ZeroMove_adAt_pullV_mul
import Theorems.hex_88.hex_c5.Thm_GlobalTheory_Mem_Col2_ZeroMove_carries_of_local
import Theorems.hex_16.hex_3e.Thm_GlobalTheory_Mem_Col2_ZeroMove_exists_splice
import Theorems.hex_bf.hex_d1.Thm_GlobalTheory_Mem_Col2_ZeroMove_ptFr_eq
import Theorems.hex_1c.hex_5a.Thm_GlobalTheory_Mem_Col2_extTo_fr
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Rebase
open Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2.ZeroMove
namespace GlobalTheory.AdForm.Rebase
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
    (hc : CMData F E) {n : ℕ} {ST SG Q SQ : Finset (HeightOneSpectrum (𝓞 E))}
    (W : Finset (HeightOneSpectrum (𝓞 F))) (p0 p1 : DecoF E n ST SG Q)
    (hdeco : p1.deco = p0.deco) (hQ1 : ∀ P ∈ Q, P.under (𝓞 F) ∈ W)
    (hoff : ∀ P, P ∈ ST ∨ P ∈ SG → P.under (𝓞 F) ∉ W) (k g1 : GL (Fin n) (AfE F E))
    (hpt : IsPtOf hc k (extTo SQ p0)) (hg1 : IsPtOf hc g1 (extTo SQ p1)) :
    ∃ κ : GL (Fin n) (AfE F E), (∀ v ∉ W, bc (prV (E := E) v) κ = 1) ∧ IsPtOf hc (k * κ) (extTo SQ p1) := by
  have hN : (extTo SQ p1).deco.1.N = (extTo SQ p0).deco.1.N := by
    show p1.deco.1.N = p0.deco.1.N
    rw [hdeco]
  have hxU : k⁻¹ * g1 ∈ UPts hc.sig 1 (FiniteAdeleRing (𝓞 F) F) := mul_mem (inv_mem hpt.uni) hg1.uni
  have hxC : Formalism.L2.Herm.Carries (k⁻¹ * g1) (Formalism.L2.Col.stdLat E n) (Formalism.L2.Col.stdLat E n) := by
    intro z
    have e1 := hpt.lat (((k : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) _) *ᵥ z)
    have e2 := hg1.lat (((k : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) _) *ᵥ z)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at e1
    rw [hN] at e2
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, ← Matrix.mulVec_mulVec, ← e2, e1]
  obtain ⟨κ, hκU, hκin, hκout⟩ := exists_splice hc.sig 1 W (k⁻¹ * g1) hxU
  have hκC : Formalism.L2.Herm.Carries κ (Formalism.L2.Col.stdLat E n) (Formalism.L2.Col.stdLat E n) :=
    carries_of_local _ κ hxC fun v => if hv : v ∈ W then Or.inl (hκin v hv) else Or.inr (hκout v hv)
  have hof : ∀ P : HeightOneSpectrum (𝓞 E), (P ∈ ST ∨ P ∈ SG) → bc (prV (E := E) (P.under (𝓞 F))) κ = 1 :=
    fun P hP => hκout _ (hoff P hP)
  have hd' : (extTo SQ p1).deco = (extTo SQ p0).deco := hdeco
  refine ⟨κ, hκout, mul_mem hpt.uni hκU, ?_, fun P x hx i hi => ?_, fun w x hx i => ?_, fun P i j => ?_⟩
  · rw [hN]
    exact GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm.carries_mul hpt.lat hκC
  · rw [adAt_pullV_mul P.1 k (hof P.1 (Or.inl P.2)), hd']
    exact hpt.f P x (by rw [← hN]; exact hx) i hi
  · rw [adAt_pullV_mul w.1 k (hof w.1 (Or.inr w.2)), hd']
    exact hpt.be w x (by rw [← hN]; exact hx) i
  · by_cases hv : P.1.under (𝓞 F) ∈ W
    · rw [adAt_mul_congr P.1 k (hκin _ hv) i j, mul_inv_cancel_left]
      exact hg1.fr P i j
    · have hQa : P.1 ∉ Q := fun h => hv (hQ1 _ h)
      rw [adAt_mul_of_one P.1 k (hκout _ hv) i j, hpt.fr P i j, extTo_fr, extTo_fr,
        ptFr_eq p0 p1 hdeco.symm hQa hQa]
end GlobalTheory.AdForm.Rebase
