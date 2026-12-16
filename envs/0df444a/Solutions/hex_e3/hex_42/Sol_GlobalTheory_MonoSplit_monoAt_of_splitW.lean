-- Prove2me | solution 1 for GlobalTheory.MonoSplit.monoAt_of_splitW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:44:52.527107+00:00
-- url     : https://prove2.me/submissions/781372de-51c8-4d80-8926-7274e4a5102a

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfSplitW
import Theorems.hex_b0.hex_a6.Thm_GlobalTheory_MonoSplit_rat_mem
import Theorems.hex_9f.hex_81.Thm_GlobalTheory_MonoSplit_atW_zero
import Theorems.hex_83.hex_75.Thm_GlobalTheory_MonoSplit_colProj_adj
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_MonoSplit_colProj_map
import Theorems.hex_38.hex_82.Thm_GlobalTheory_MonoSplit_map_mulVec
import Theorems.hex_bc.hex_e4.Thm_GlobalTheory_MonoSplit_mz
import Theorems.hex_48.hex_de.Thm_GlobalTheory_MonoSplit_mo
import Theorems.hex_7c.hex_c8.Thm_GlobalTheory_MonoSplit_single_int
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_9a.hex_e8.Thm_Formalism_L2_G_Cmp_rat_mem
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_58.hex_2b.Thm_GlobalTheory_OrientedSmall_gram_conjTranspose
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a0.hex_64.Thm_GlobalTheory_SeeSaw_SplitLat_colMul_rat
import Theorems.hex_ea.hex_f0.Thm_GlobalTheory_SeeSaw_SplitLat_mulVec_eq_sum_colMul
import Theorems.hex_42.hex_78.Thm_GlobalTheory_SeeSaw_SplitLat_qX_e
import Theorems.hex_fa.hex_fe.Thm_GlobalTheory_SeeSaw_SplitLat_qY_e
import Theorems.hex_1d.hex_d3.Thm_GlobalTheory_SeeSaw_SplitLat_wittDecomposition_coreProj_mul_core_eq_one
import Theorems.hex_27.hex_2d.Thm_GlobalTheory_SeeSaw_SplitLat_wittDecomposition_coreProj_mul_e_eq_zero
import Theorems.hex_cb.hex_2e.Thm_GlobalTheory_SeeSaw_SplitLat_wittZeroProjection_mul_dualBasis_eq_zero
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_ba.hex_0d.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_qX_e__badd3a4c9eac
import Theorems.hex_42.hex_b8.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_qX_i__8597180175fa
import Theorems.hex_7f.hex_dc.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_qY_e__fa2ffe7d6cc9
import Theorems.hex_be.hex_c1.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_qY_i__7d3892ca6869
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel Matrix NumberField
open GlobalTheory.FinPl.FrameLat GlobalTheory.SeeSaw.SplitLat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MonoSplit
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)
namespace GlobalTheory.MonoSplit
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} {L₀ : Lat S₀} (hL : IsSelfDualC S L)
    (hL₀ : IsSelfDualC S₀ L₀) (H : SplitW p d L L₀) : MonoAt d L L₀ p.v := by
  have hX : ∀ i u, atW p u ∈ latV S L (· = p.v) → atW p ((colProj d.qX d.e i).map (prE p) *ᵥ u) ∈ latV S L (· = p.v) := by
    intro i u hu
    rw [colProj_map, H, map_mulVec, map_mulVec, map_mulVec, SeeSaw.SplitLat.qX_e, SeeSaw.SplitLat.qY_e, SeeSaw.SplitLat.wittDecomposition_coreProj_mul_e_eq_zero, mo, mz, mz, Matrix.one_mulVec,
      Matrix.zero_mulVec, Matrix.zero_mulVec, atW_zero]
    exact ⟨single_int i (((H u).1 hu).1 i), fun _ => zero_mem _, zero_mem _⟩
  have hY : ∀ i u, atW p u ∈ latV S L (· = p.v) → atW p ((colProj d.qY d.e' i).map (prE p) *ᵥ u) ∈ latV S L (· = p.v) := by
    intro i u hu
    rw [colProj_map, H, map_mulVec, map_mulVec, map_mulVec, SeeSaw.SplitLat.qX_e', SeeSaw.SplitLat.qY_e', SeeSaw.SplitLat.wittZeroProjection_mul_dualBasis_eq_zero, mo, mz, mz, Matrix.one_mulVec,
      Matrix.zero_mulVec, Matrix.zero_mulVec, atW_zero]
    exact ⟨fun _ => zero_mem _, single_int i (((H u).1 hu).2.1 i), zero_mem _⟩
  have hq : ∀ u, atW p u ∈ latV S L (· = p.v) → atW p (d.q0.map (prE p) *ᵥ u) ∈ latV S₀ L₀ (· = p.v) :=
    fun u hu => ((H u).1 hu).2.2
  have hi : ∀ u, atW p u ∈ latV S₀ L₀ (· = p.v) → atW p (d.i₀.map (prE p) *ᵥ u) ∈ latV S L (· = p.v) := by
    intro u hu
    rw [H, map_mulVec, map_mulVec, map_mulVec, SeeSaw.SplitLat.qX_i₀, SeeSaw.SplitLat.qY_i₀, SeeSaw.SplitLat.wittDecomposition_coreProj_mul_core_eq_one, mo, mz, Matrix.one_mulVec, Matrix.zero_mulVec]
    exact ⟨fun _ => zero_mem _, fun _ => zero_mem _, hu⟩
  have a1 : S₀.gram * d.q0 = d.i₀ᴴ * S.gram := Matrix.mul_nonsing_inv_cancel_left _ _ (GlobalTheory.LatVac.gram_det_isUnit S₀)
  have a2 : S.gram * d.i₀ = d.q0ᴴ * S₀.gram := by
    have := congrArg Matrix.conjTranspose a1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, gram_conjTranspose,
      gram_conjTranspose] at this
    exact this.symm
  intro y
  constructor
  · intro hy
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · change colMul (rat d.e) i ((rat d.qX *ᵥ y) i) ∈ _
      rw [colMul_rat]
      exact rat_mem p _ _ hL hL (colProj_adj d.e d.e' i) (hX i) (hY i) hy
    · change colMul (rat d.e') i ((rat d.qY *ᵥ y) i) ∈ _
      rw [colMul_rat]
      exact rat_mem p _ _ hL hL (colProj_adj d.e' d.e i) (hY i) (hX i) hy
    · exact rat_mem p d.q0 d.i₀ hL hL₀ a1 hq hi hy
  · rintro ⟨h1, h3, h2⟩
    have e : y = d.jX *ᵥ (d.pX *ᵥ y) + d.j0 *ᵥ (d.p0 *ᵥ y) + d.jY *ᵥ (d.pY *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec,
        d.sum_eq_one, Matrix.one_mulVec]
    rw [e, mulVec_eq_sum_colMul d.jX, mulVec_eq_sum_colMul d.jY]
    refine add_mem (add_mem (sum_mem fun i _ => h1 i) ?_) (sum_mem fun i _ => h3 i)
    exact rat_mem p d.i₀ d.q0 hL₀ hL a2 hi hq h2
end GlobalTheory.MonoSplit
