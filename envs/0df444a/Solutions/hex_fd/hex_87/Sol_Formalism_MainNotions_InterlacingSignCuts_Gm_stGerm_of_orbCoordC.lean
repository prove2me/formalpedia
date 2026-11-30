-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.stGerm_of_orbCoordC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:15:04.761647+00:00
-- url     : https://prove2.me/submissions/ffc36423-2b92-4cf1-b5dc-083360d4a4bc

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_f6.hex_92.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_wMat_det_ne
import Theorems.hex_69.hex_3d.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_norm_le_fNorm
import Theorems.hex_06.hex_36.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_continuous_mdet
import Theorems.hex_f5.hex_cb.Thm_Formalism_FourierDecayAlt_P_G3_wMat_det_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (hG : Germ) :
    ∃ C : ℝ, ∀ C₁ ≥ C, ∀ C₂ ≥ C, OrbCoordC C₁ C₂ → stGerm C₁ C₂ := by
  obtain ⟨C, hC⟩ := hG
  refine ⟨(C : ℝ), fun C₁ h1 C₂ h2 hO s cψ hs hc => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 + 1 := ⟨s - 2, by omega⟩
  obtain ⟨ph, hph, H⟩ := hC m cψ hc
  refine ⟨ph, hph, ?_⟩
  intro E _ _ _ Φ A hA hsm hbd ν hν K hK h0 ε hε
  have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hCnn : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hs0 : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
  have hA' : (C : ℝ) * ((m : ℝ) + 2) ^ 3 ≤ A := by
    rw [hcast] at hA
    exact le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) hA
  have hA0 : 0 ≤ A := le_trans (by positivity) hA'

  have hKd : IsCompact (detSet (m + 1) K) := hK.image (continuous_const.mul continuous_id)
  have h0d : (0 : ℂ) ∉ detSet (m + 1) K := by
    rintro ⟨D, hD, hD0⟩
    rcases mul_eq_zero.1 hD0 with h | h
    · exact wMat_det_ne _ h
    · exact h0 (h ▸ hD)
  obtain ⟨CK, hCK⟩ := hbd _ hKd h0d
  obtain ⟨δ, hδ, Hδ⟩ := H A hA' K hK h0 |CK| ε hε
  have hDB : DerivBound (C * (m + 2) ^ 2) (detSet (m + 1) K) (fun Z => |CK| * ‖Z‖ ^ (-A)) Φ := by
    intro Z hZ
    have hZ0 : mdet Z ≠ 0 := fun h => h0d (h ▸ hZ)
    refine ⟨?_, fun j hj => ?_⟩
    · have hopen : IsOpen {Z : Msq (m + 1 + 1) | mdet Z ≠ 0} :=
        isOpen_ne_fun (continuous_mdet _) continuous_const
      exact contDiffAt_infty.1 (hsm.contDiffAt (hopen.mem_nhds hZ0)) _
    · have hj' : (j : ℝ) ≤ C₁ * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        rw [hcast]
        have : (j : ℝ) ≤ (C : ℝ) * ((m : ℝ) + 2) ^ 2 := by exact_mod_cast hj
        exact le_trans this (mul_le_mul_of_nonneg_right h1 (by positivity))
      refine le_trans (hCK j hj' Z hZ) ?_
      have hZne : Z ≠ 0 := by
        rintro rfl
        apply hZ0
        unfold mdet
        have : (Matrix.of (0 : Msq (m + 1 + 1))) = (0 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ) := rfl
        rw [this, Matrix.det_zero]
      have hpos : 0 < ‖Z‖ := norm_pos_iff.2 hZne
      have hle : fNorm Z ^ (-A) ≤ ‖Z‖ ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos hpos (norm_le_fNorm Z) (by linarith)
      calc CK * fNorm Z ^ (-A) ≤ |CK| * fNorm Z ^ (-A) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ ≤ |CK| * ‖Z‖ ^ (-A) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  refine ⟨δ, hδ, fun t c ht hlt hD => ?_⟩
  have hrem := Hδ E Φ hDB t c ht hlt hD
  obtain ⟨hB, hL⟩ := hO m cψ hc E Φ A hA ⟨hsm, hbd⟩ ν hν
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply h0
    simpa using hD
  have hDne : c * t ^ (m + 1) ≠ 0 := mul_ne_zero hc0 (pow_ne_zero _ ht)
  rw [hB t c ht hc0]
  have hsum : ∀ z ∈ (Polynomial.nthRoots (m + 1 + 1) ((-1) ^ (m + 1 + 1 + 1) * (c * t ^ (m + 1 + 1 - 1)))).toFinset,
      ((‖z‖ ^ ((m + 1 + 1 - 1) ^ 2) : ℝ) * ph z * psiC cψ (((m + 1 + 1 : ℕ) : ℂ) * z / t)) •
          OmG cψ (ν (gZW (m + 1 + 1) z)) Φ (gZW (m + 1 + 1) z) =
        (((‖z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * ph z * psi cψ (((m : ℂ) + 2) * z / t)) • OmLong cψ (m + 1) Φ z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)] at hz
      have : (0 : ℂ) ^ (m + 1 + 1) = 0 := by simp
      rw [this] at hz
      have h1 : ((-1 : ℂ)) ^ (m + 1 + 1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_ne_zero h1 (by simpa using hDne)) hz.symm
    rw [hL z hz0]
    have e1 : ((m + 1 + 1 : ℕ) : ℂ) = (m : ℂ) + 2 := by push_cast; ring
    rw [e1]
    rfl
  rw [Finset.sum_congr rfl hsum]
  have e1 : ((m + 1 + 1 : ℕ) : ℂ) = (m : ℂ) + 2 := by push_cast; ring
  rw [e1]
  simp only [remainder, mainTerm, rootSet] at hrem
  rw [← Complex.coe_smul]
  exact hrem
end Formalism.MainNotions.InterlacingSignCuts.Gm
