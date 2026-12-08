-- Prove2me | solution 1 for GlobalTheory.FibreAtTauEmb.mem_NW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:42:51.37601+00:00
-- url     : https://prove2.me/submissions/d59d0e89-406e-434a-aeea-1da8bc76449d

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingRealComponentUnipotentRadical
import Theorems.hex_85.hex_59.Thm_GlobalTheory_FibreAtTauEmb_herm_mulVec
import Theorems.hex_1c.hex_23.Thm_GlobalTheory_FibreAtTauEmb_eq_zero_of_herm
import Theorems.hex_f0.hex_68.Thm_GlobalTheory_FibreAtTauEmb_herm_conj
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_FibreAtTauEmb_mem_range_iff
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_d4.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_herm_conj
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_c9.hex_08.Thm_GlobalTheory_CuspCompare_forall_mulVec_eq_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_9c.hex_89.Thm_GlobalTheory_Published_CoefficientsCuspidal_herm_mulVec
import Theorems.hex_5a.hex_b2.Thm_GlobalTheory_Published_LandherrSt_herm_mulVec
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_SelfDualGenus_herm_mulVec
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_6c.Thm_GlobalTheory_TauLat_mem_range_iff
import Theorems.hex_bd.hex_c0.Thm_GlobalTheory_TestLat_SlopeModel_mem_range_iff
import Theorems.hex_e8.hex_73.Thm_GlobalTheory_TraceDualFamily_mem_range_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ef.hex_db.Thm_GlobalTheory_UnRep_ReflStep_herm_conj
import Theorems.hex_60.hex_cc.Thm_GlobalTheory_herm_mulVec
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_25.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_herm
import Theorems.hex_25.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FibreAtTauEmb
variable {n r : ℕ} {ε : Fin n → Bool} {G P : Matrix (Fin n) (Fin n) ℂ} {K : Matrix (Fin n) (Fin r) ℂ}
namespace GlobalTheory.FibreAtTauEmb
theorem _root_.solution (hP : IsUnit P) (hPG : Pᴴ * Formalism.REAL.Jm ε * P = G) (hG : Gᴴ = G) (u : Formalism.REAL.UJ ε)
    (m : Matrix (Fin n) (Fin n) ℂ) (hu : Formalism.MainNotions.S.umat u = P * m * P⁻¹) :
    u ∈ GlobalTheory.Dec.NW ε (LinearMap.range (P * K).mulVecLin) ↔
      ((m - 1) * K = 0 ∧ (Kᴴ * G) * (m - 1) = 0 ∧ ∀ y, (Kᴴ * G) *ᵥ y = 0 → ∃ a, (m - 1) *ᵥ y = K *ᵥ a) := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hP1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hd
  have hP2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  have e1 : ∀ y, (Formalism.MainNotions.S.umat u - 1) *ᵥ y = P *ᵥ ((m - 1) *ᵥ (P⁻¹ *ᵥ y)) := fun y => by
    have : Formalism.MainNotions.S.umat u - 1 = P * (m - 1) * P⁻¹ := by
      rw [hu, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP1]
    rw [this, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e2 : ∀ y, P⁻¹ *ᵥ (P *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec]
  have e3 : ∀ y, P *ᵥ (P⁻¹ *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hP1, Matrix.one_mulVec]
  have Pinj : ∀ x y, P *ᵥ x = P *ᵥ y → x = y := fun x y h => by rw [← e2 x, h, e2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rw [← GlobalTheory.CuspCompare.forall_mulVec_eq_zero]
      intro a
      have := h1 (P *ᵥ (K *ᵥ a)) ((mem_range_iff _).2 ⟨a, rfl⟩)
      rw [e1, e2] at this
      rw [← Matrix.mulVec_mulVec]
      exact Pinj _ _ (this.trans (Matrix.mulVec_zero P).symm)
    · rw [← GlobalTheory.CuspCompare.forall_mulVec_eq_zero]
      intro y
      rw [← Matrix.mulVec_mulVec]
      refine eq_zero_of_herm hG _ fun a => ?_
      have := h3 (P *ᵥ y) (P *ᵥ (K *ᵥ a)) ((mem_range_iff _).2 ⟨a, rfl⟩)
      rwa [e1, e2, herm_conj hPG] at this
    · have := h2 (P *ᵥ y) fun x hx => by
        obtain ⟨a, rfl⟩ := (mem_range_iff x).1 hx
        rw [herm_conj hPG, herm_mulVec hG, hy, dotProduct_zero, star_zero]
      rw [e1, e2] at this
      obtain ⟨a, ha⟩ := (mem_range_iff _).1 this
      exact ⟨a, Pinj _ _ ha⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun y x hx => ?_⟩
    · obtain ⟨a, rfl⟩ := (mem_range_iff x).1 hx
      rw [e1, e2, Matrix.mulVec_mulVec _ (m - 1) K, h1, Matrix.zero_mulVec, Matrix.mulVec_zero]
    · have hz : (Kᴴ * G) *ᵥ (P⁻¹ *ᵥ y) = 0 := eq_zero_of_herm hG _ fun a => by
        have := hy (P *ᵥ (K *ᵥ a)) ((mem_range_iff _).2 ⟨a, rfl⟩)
        rwa [← e3 y, herm_conj hPG] at this
      obtain ⟨a, ha⟩ := h3 _ hz
      rw [e1, ha]
      exact (mem_range_iff _).2 ⟨a, rfl⟩
    · obtain ⟨a, rfl⟩ := (mem_range_iff x).1 hx
      rw [e1, herm_conj hPG, herm_mulVec hG, Matrix.mulVec_mulVec _ (Kᴴ * G) (m - 1), h2, Matrix.zero_mulVec,
        dotProduct_zero, star_zero]
end GlobalTheory.FibreAtTauEmb
