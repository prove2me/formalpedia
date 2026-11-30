-- Prove2me | solution 1 for GlobalTheory.ThetaSupPair.sup_translate_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:57.028947+00:00
-- url     : https://prove2.me/submissions/80bf7151-2171-4a46-96e3-1b037e9b8532

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_5e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsLinearIndependentNormLeSuccMin
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralLeOfDisjointTranslates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
import Theorems.hex_fd.hex_be.Thm_GlobalTheory_ThetaSupPair_sup_le_coord
import Theorems.hex_f1.hex_e2.Thm_GlobalTheory_ThetaSupPair_inner_coordEq
import Theorems.hex_3c.hex_0f.Thm_GlobalTheory_ThetaSupPair_normSq_U
import Theorems.hex_d6.hex_c2.Thm_GlobalTheory_ThetaSupPair_area_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_98.Thm_GlobalTheory_CurveLattice_exists_periodPair_lamOf
import Theorems.hex_86.hex_d8.Thm_GlobalTheory_NormSum_letters_and_sizes
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSupPair
open MeasureTheory
namespace GlobalTheory.ThetaSupPair
theorem _root_.solution : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ →
    ∀ (N N' : ℕ) L L', SD D L → SD D L' → ∀ G ∈ Th D (tor0 D cc δ) L L', ∀ (y z : VC D N N'),
      ‖U D (tor0 D cc δ) y G z‖ ^ 2 ≤
        3 * (2 * ((fF D * N * N' : ℕ) : ℝ) * D.host.rdE + 1) ^ (fF D * N * N') *
          normSq D (tor0 D cc δ) (La D (tor0 D cc δ) L L') G *
          Real.exp (Real.pi * (Hf D (tor0 D cc δ) z z).re) := by
  intro D hD cc δ hC N N' L L' hL hL' G hG y z
  obtain ⟨P, hP⟩ := GlobalTheory.CurveLattice.exists_periodPair_lamOf D cc δ hC
  obtain ⟨-, hlog, hrd, -, hcard, -⟩ := GlobalTheory.NormSum.letters_and_sizes D hD
  obtain ⟨-, -, hint, huni, -, hspan, hq⟩ := GlobalTheory.ThetaLine.theta_line D hD cc δ hC N N'
    (La D (tor0 D cc δ) L L') (Or.inr ⟨L, L', hL, hL', rfl⟩)
  set T := tor0 D cc δ with hT
  have hd : (0 : ℝ) < D.host.d := by exact_mod_cast D.host.hyp.2.1.pos
  have hsd : 0 < Real.sqrt D.host.d := Real.sqrt_pos.2 hd
  have ha : 0 < area T.abelian₂ := area_pos (lamOf D cc δ) P hP
  have hc : (((Real.sqrt (area T.abelian₂))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 ha)).ne'
  set φ := coordEq D N N' _ hc with hφ
  have hin : ∀ x y, inner ℂ (φ y) (φ x) = Hf D T x y := inner_coordEq D T N N' ha hc
  have hn : ∀ x, ‖φ x‖ ^ 2 = (Hf D T x x).re := by
    intro x
    rw [← hin, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  have hsq : Real.sqrt D.host.d ≤ D.host.rdE := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [← Real.log_le_log_iff hd (by positivity), Real.log_pow]
    exact_mod_cast hlog
  haveI i1 : (volume : Measure (Fin N → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI i2 : (volume : Measure (Fin N' → Fin N → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  haveI i3 : (volume : Measure (VC D N N')).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨hex, hB⟩ := sup_le_coord (volume : Measure (VC D N N')) _ φ (La D T L L') D.host.rdE hrd
    (by
      intro x hx h0
      obtain ⟨m, hm⟩ := hq x hx
      rw [qH, ← hn] at hm
      have hp : 0 < ‖φ x‖ ^ 2 := by
        have : φ x ≠ 0 := by simpa using h0
        positivity
      have hm0 : (0 : ℝ) < m := by rw [← hm]; positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast hm0)
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
    hspan
    (by
      intro x
      simp only [hin]
      exact ⟨fun hx y hy => hint x hx y hy, huni x⟩)
    G hG.1
    (by
      intro x hx z
      have h1 := congrArg (fun t => ‖t‖ ^ 2) (hG.2 x hx z)
      have h2 : ‖al D T x‖ = 1 := by simp [al, norm_zpow]
      simp only [norm_mul, h2, one_mul] at h1
      rw [hn, hn, ← h1, normSq_U, mul_assoc (_ * _), ← Real.exp_add]
      simp)
  have := hB _ (Classical.epsilon_spec hex) (z + y)
  simp only [hn] at this
  have hcd : Fintype.card (D.what₂.Tau × Fin N' × Fin N) = fF D * N * N' := by
    simp only [Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hcd] at this
  rw [normSq_U]
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
end GlobalTheory.ThetaSupPair
