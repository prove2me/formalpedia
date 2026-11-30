-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_Dx2_VV_caseB__bef37d9eb496
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:57.931557+00:00
-- url     : https://prove2.me/submissions/3720231d-6c7c-4c5f-8661-657530f03e35

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_21.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_self_alt
import Theorems.hex_4d.hex_0c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_neg_right
import Theorems.hex_a4.hex_1f.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_neg_left
import Theorems.hex_4a.hex_2a.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_rsmul_left
import Theorems.hex_9a.hex_70.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_rsmul_right
import Theorems.hex_fa.hex_b6.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_DF_herm_z__54032ba00121
import Theorems.hex_41.hex_36.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_YB_gram
import Theorems.hex_b4.hex_66.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_YB_perp
import Theorems.hex_e5.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_sig_UH
import Theorems.hex_7b.hex_93.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_sig_u
import Theorems.hex_f8.hex_66.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_sig_fix
import Theorems.hex_39.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_m0_mulVec_invariant
import Theorems.hex_4b.hex_a0.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_orthoProj_m0_intertwine
import Theorems.hex_68.hex_22.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_add
import Theorems.hex_84.hex_eb.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_smul
import Theorems.hex_82.hex_83.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_sub
import Theorems.hex_aa.hex_f4.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_self
import Theorems.hex_ec.hex_66.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_perp
import Theorems.hex_bc.hex_30.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_monomialMatrix_adj
import Theorems.hex_62.hex_65.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_mul_UH
import Theorems.hex_07.hex_04.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_cs
import Theorems.hex_66.hex_cd.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_lastI
import Theorems.hex_1d.hex_a6.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_reduced_matrix_of_stabilizer
import Theorems.hex_3d.hex_80.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_cast_or_last
import Theorems.hex_95.hex_ce.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_cs
import Theorems.hex_4b.hex_63.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_smat_comm_Hpk
import Theorems.hex_d6.hex_e6.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_add_left
import Theorems.hex_79.hex_50.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_add_right
import Theorems.hex_8e.hex_b2.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_left
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_b1.hex_0b.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_sub_left
import Theorems.hex_2a.hex_c4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_sub_right
import Theorems.hex_70.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_add_left
import Theorems.hex_86.hex_82.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_add_right
import Theorems.hex_0e.hex_a9.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_neg_left
import Theorems.hex_18.hex_68.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_neg_right
import Theorems.hex_68.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_smul_left
import Theorems.hex_bd.hex_53.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_sub_left
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_62.hex_1d.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_add_left
import Theorems.hex_03.hex_ee.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_add_right
import Theorems.hex_67.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_left
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ce.hex_d2.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_add_left
import Theorems.hex_99.hex_bf.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_add_right
import Theorems.hex_f4.hex_f9.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_left
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_14.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_sub_left
import Theorems.hex_86.hex_ae.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_sub_right
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_3a.hex_fc.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_left
import Theorems.hex_d2.hex_6a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_right
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_36.hex_3e.Thm_PI_StabPairsW_herm_es
import Theorems.hex_6f.hex_75.Thm_PI_StabSplit_UnipW_herm_add_left
import Theorems.hex_70.hex_3a.Thm_PI_StabSplit_UnipW_herm_add_right
import Theorems.hex_6b.hex_2c.Thm_PI_StabSplit_UnipW_herm_sub_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.VV
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.VV
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    (hbase : Formalism.FourierDecayAlt.D.IsBaseFrame S ν' m₀) (π : Equiv.Perm (Fin (r + 1))) (d0 : Fin (r + 1) → ℂ)
    (hd0 : ∀ a, d0 a ≠ 0) (hB : π (Fin.last r) = Fin.last r)
    (hG : Tz k r S.z * Tz k r S.z' < Complex.normSq (d0 (Fin.last r))) :
    ∃ σ : B.Mat k r, m₀ * σ ∈ B.GV k r ∧ Zhat k r S.z S.z' (m₀ * σ) = C2.monoP π d0 ∧
      Formalism.FourierDecayAlt.D.IsDFrame S ν' m₀ (m₀ * σ) ∧ σ ∈ UH (Hpk k r) ∧
      (∀ x, inWb k r x → herm (Hpk k r) x S.z' = 0 → herm (Hpk k r) x ν' = 0 → σ *ᵥ x = x) ∧
      (∀ g ∈ UH (Hpk k r), (∀ a : Fin r, g *ᵥ ee k r a = ee k r a ∧ g *ᵥ es k r a = es k r a) →
        g *ᵥ S.z' = S.z' → g *ᵥ ν' = ν' → σ * g = g * σ) := by
  obtain ⟨hν, hνz, hνν, ⟨hmU, hmfix⟩, hmz⟩ := hbase
  have hme : ∀ a : Fin r, m₀ *ᵥ ee k r a = ee k r a := fun a => (hmfix a a.isLt).1
  have hms : ∀ a : Fin r, m₀ *ᵥ es k r a = es k r a := fun a => (hmfix a a.isLt).2
  have hz := S.z_mem
  have hz' := S.z'_mem
  have hT := S.T_pos
  have hT' := S.T'_pos
  set s := Real.sqrt (Tz k r S.z') with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hT'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hs2 : s ^ 2 = Tz k r S.z' := Real.sq_sqrt hT'.le
  have hzz : herm (Hpk k r) S.z' S.z' = -((s : ℂ) ^ 2) := by
    rw [herm_self_alt]; congr 1; exact_mod_cast hs2.symm
  have hzz0 : herm (Hpk k r) S.z' S.z' ≠ 0 := by rw [hzz]; simpa using hs'
  set μ := Real.sqrt (Tz k r S.z' / Tz k r S.z) with hμdef
  have hμ : 0 < μ := Real.sqrt_pos.2 (div_pos hT' hT)
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hμ2 : μ ^ 2 = Tz k r S.z' / Tz k r S.z := Real.sq_sqrt (div_pos hT' hT).le
  set d' : Fin (r + 1) → ℂ := fun b => if π b = Fin.last r then (μ : ℂ) * d0 b else d0 b with hd'def
  have hd' : ∀ b, d' b ≠ 0 := by
    intro b; simp only [hd'def]; split_ifs
    · exact mul_ne_zero hμ' (hd0 b)
    · exact hd0 b
  have hne : ∀ b : Fin r, π b.castSucc ≠ Fin.last r := by
    intro b h; rw [← hB] at h; exact Fin.castSucc_ne_last b (π.injective h)
  have hdl : d' (Fin.last r) = (μ : ℂ) * d0 (Fin.last r) := by simp [hd'def, hB]
  have hdb : ∀ b : Fin r, d' b.castSucc = d0 b.castSucc := by
    intro b; simp only [hd'def]; rw [if_neg (hne b)]

  set N := Complex.normSq (d' (Fin.last r)) with hNdef
  have hN : s ^ 4 < N := by
    rw [hNdef, hdl, Complex.normSq_mul, Complex.normSq_ofReal]
    have : s ^ 4 = μ * μ * (Tz k r S.z * Tz k r S.z') := by
      have e1 : μ * μ = μ ^ 2 := by ring
      rw [e1, hμ2, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; field_simp
    rw [this]; exact mul_lt_mul_of_pos_left hG (by positivity)
  have hN0 : 0 < N := lt_trans (by positivity) hN
  set κ := Real.sqrt (1 / s ^ 2 - s ^ 2 / N) with hκdef
  have hκarg : 0 < 1 / s ^ 2 - s ^ 2 / N := by
    rw [sub_pos, div_lt_div_iff₀ hN0 (by positivity)]; nlinarith [hN]
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hκarg
  have hκ2 : κ ^ 2 = 1 / s ^ 2 - s ^ 2 / N := Real.sq_sqrt hκarg.le
  have hκr : κ ^ 2 * s ^ 2 * N = N - s ^ 4 := by rw [hκ2]; field_simp
  have hDD : d' (Fin.last r) * conj (d' (Fin.last r)) = ((N : ℝ) : ℂ) := by rw [hNdef, Complex.mul_conj]
  have hκ : (κ : ℂ) ^ 2 * (s : ℂ) ^ 2 * (d' (Fin.last r) * conj (d' (Fin.last r))) =
      d' (Fin.last r) * conj (d' (Fin.last r)) - (s : ℂ) ^ 4 := by
    rw [hDD]; exact_mod_cast hκr
  set Y := YB π d' S.z' ν' s κ with hYdef
  set σ := smat (Hpk k r) (uB S.z' ν') (wB S.z' ν' s) Y with hσdef
  have hσU : σ ∈ UH (Hpk k r) :=
    sig_UH Y hz' hν hs hzz hνz hνν (YB_gram π d' hz' hν hs hzz hνz hνν hd' κ hκ hB)
      (fun x hx i => YB_perp π d' κ x hx i)
  have hσu : ∀ i, σ *ᵥ uB S.z' ν' i = Y i := sig_u Y hz' hν hs hzz hνz hνν
  have hγ : m₀ * σ ∈ UH (Hpk k r) := mul_UH hmU hσU
  have hzν := herm_zν hνz
  have hσe : ∀ b : Fin r, σ *ᵥ ee k r b = Y (Sum.inl (Sum.inl b)) := fun b => hσu (Sum.inl (Sum.inl b))
  have hσz : σ *ᵥ S.z' = Y (Sum.inr 0) := hσu (Sum.inr 0)
  have hσn : σ *ᵥ ν' = Y (Sum.inr 1) := hσu (Sum.inr 1)
  have hZ : Zhat k r S.z S.z' (m₀ * σ) = C2.monoP π d0 := by
    ext a b
    rw [reduced_matrix_of_stabilizer m₀ σ hmU hme μ hμ.ne' hmz]
    rcases cast_or_last b with hbl | ⟨b', rfl⟩ <;> rcases cast_or_last a with hal | ⟨a', rfl⟩
    · subst hbl hal
      rw [fvec_lastI, fvec_lastI, hσz]
      simp [hYdef, YB, C2.monoP, hB, hdl, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz', h_w_ee hν, h_w_es hz', h_w_es hν, h_ee_w hz', h_ee_w hν, h_es_w hz', h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]
      field_simp
    · subst hbl
      rw [fvec_lastI, fvec_cs, hσz]
      have h1 : ¬ (a'.castSucc = π (Fin.last r)) := by rw [hB]; exact Fin.castSucc_ne_last a'
      simp [hYdef, YB, C2.monoP, h1, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz', h_w_ee hν, h_w_es hz', h_w_es hν, h_ee_w hz', h_ee_w hν, h_es_w hz', h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]
    · subst hal
      rw [fvec_lastI, fvec_cs, hσe]
      have h1 : ¬ (Fin.last r = π b'.castSucc) := fun h => hne b' h.symm
      simp [hYdef, YB, C2.monoP, h1, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz', h_w_ee hν, h_w_es hz', h_w_es hν, h_ee_w hz', h_ee_w hν, h_es_w hz', h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]
    · rw [fvec_cs, fvec_cs, hσe]
      have e : (a'.castSucc = π b'.castSucc) ↔ (piX π b' = a') := by
        rw [← piX_spec π b' (hne b')]; constructor
        · intro h; exact (Fin.castSucc_injective _ h).symm
        · rintro rfl; rfl
      simp [hYdef, YB, C2.monoP, e, hdb b', B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz', h_w_ee hν, h_w_es hz', h_w_es hν, h_ee_w hz', h_ee_w hν, h_es_w hz', h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]
  have hγu : IsUnit (m₀ * σ).det := (Formalism.FourierDecayAlt.P.unitary_group_closed k r).unit _ hγ
  have hm0u : IsUnit m₀.det := (Formalism.FourierDecayAlt.P.unitary_group_closed k r).unit _ hmU
  have hDl : d0 (Fin.last r) ≠ 0 := hd0 _
  have hDc : conj (d0 (Fin.last r)) ≠ 0 := by simpa using hDl
  refine ⟨σ, hγ, hZ, ⟨?_, ?_, ?_⟩, hσU, ?_, ?_⟩
  ·
    refine ⟨μ * κ, mul_pos hμ hκ0, ?_⟩
    have hcof : Formalism.FourierDecayAlt.D.cofR S (m₀ * σ) =
        ((C2.monoP π d0).det * (d0 (Fin.last r))⁻¹) • (m₀ *ᵥ (σ *ᵥ S.z')) := by
      unfold Formalism.FourierDecayAlt.D.cofR; rw [hZ]
      rw [Finset.sum_eq_single (Fin.last r)]
      · rw [monomialMatrix_adj π d0 hd0, if_pos hB, fvec_lastI, Matrix.mulVec_mulVec]
      · intro b _ hbne
        have : π b ≠ Fin.last r := by intro h; rw [← hB] at h; exact hbne (π.injective h)
        rw [monomialMatrix_adj π d0 hd0, if_neg this]; simp
      · simp
    rw [hcof, prW_smul, orthoProj_m0_intertwine m₀ hmU hme hms hz hz' μ hμ.ne' hmz hzz0, hσz]
    simp only [hYdef, YB, Matrix.cons_val_zero]
    rw [prW_smul, prW_sub, prW_smul, prW_perp hν hνz, prW_self hz' hzz0, sub_zero, hZ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul, hdl]
    congr 1
    push_cast; field_simp
  ·
    refine ⟨κ, hκ0, ?_⟩
    have hcof : Formalism.FourierDecayAlt.D.cofL S (m₀ * σ) =
        (conj ((C2.monoP π d0).det * (d0 (Fin.last r))⁻¹)) • S.z := by
      unfold Formalism.FourierDecayAlt.D.cofL; rw [hZ]
      rw [Finset.sum_eq_single (Fin.last r)]
      · rw [monomialMatrix_adj π d0 hd0, if_pos hB, fvec_lastI]
      · intro a _ hane; rw [monomialMatrix_adj π d0 hd0, if_neg (by rw [hB]; exact Ne.symm hane)]; simp
      · simp
    set Dp := d' (Fin.last r) with hDpdef
    have hvec : (-(conj Dp / (s : ℂ) ^ 2)) • Y (Sum.inr 0) + ((κ : ℂ) * conj Dp) • Y (Sum.inr 1) = S.z' := by
      simp only [hYdef, YB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show ∀ (α β p q c1 c2 : ℂ), α • (p • (c1 • ν' - S.z')) + β • (q • (ν' - c2 • S.z')) =
          (α * p * c1 + β * q) • ν' + (-(α * p) - β * q * c2) • S.z' from by intros; module]
      have h0 : -(conj Dp / (s : ℂ) ^ 2) * (Dp / (s : ℂ) ^ 2) * ((κ : ℂ) * (s : ℂ) ^ 2) +
          (κ : ℂ) * conj Dp * (Dp / (s : ℂ) ^ 2) = 0 := by field_simp; ring
      have h1 : -(-(conj Dp / (s : ℂ) ^ 2) * (Dp / (s : ℂ) ^ 2)) - (κ : ℂ) * conj Dp * (Dp / (s : ℂ) ^ 2) * (κ : ℂ) = 1 := by
        field_simp
        first | linear_combination -hκ | linear_combination hκ | linear_combination (-1 : ℂ) * hκ
      rw [h0, h1, zero_smul, zero_add, one_smul]
    set w := (μ : ℂ)⁻¹ • ((-(conj Dp / (s : ℂ) ^ 2)) • S.z' + ((κ : ℂ) * conj Dp) • ν') with hwdef
    have hw : (m₀ * σ) *ᵥ w = S.z := by
      rw [hwdef, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hσz, hσn, hvec, hmz, smul_smul, inv_mul_cancel₀ hμ', one_smul]
    have hinv : (m₀ * σ)⁻¹ *ᵥ S.z = w := by
      rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hγu, Matrix.one_mulVec]
    rw [hcof, Matrix.mulVec_smul, hinv, hwdef, prW_smul, prW_smul, prW_add, prW_smul, prW_smul, prW_self hz' hzz0,
      prW_perp hν hνz, hZ, smul_zero, zero_add, smul_smul, smul_smul, hdl]
    congr 1
    simp only [map_mul, map_inv₀, Complex.conj_ofReal]
    field_simp
  ·
    intro u hu
    set v := m₀⁻¹ *ᵥ u with hvdef
    have hmv : m₀ *ᵥ v = u := by
      rw [hvdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hm0u, Matrix.one_mulVec]
    have hv1 : ∀ a : Fin r, herm (Hpk k r) v (ee k r a) = 0 := by
      intro a; have := (hu a.castSucc).1; rw [fvec_cs, ← hmv, ← hme a, herm_m0_mulVec_invariant m₀ hmU] at this; exact this
    have hzeq : S.z = (μ : ℂ)⁻¹ • (m₀ *ᵥ S.z') := by rw [hmz, smul_smul, inv_mul_cancel₀ hμ', one_smul]
    have hv2 : herm (Hpk k r) v S.z' = 0 := by
      have := (hu (Fin.last r)).1
      rw [fvec_lastI, ← hmv, hzeq, B2x4.herm_smul_right, herm_m0_mulVec_invariant m₀ hmU] at this
      simpa [hμ'] using this
    have hvY : ∀ a, herm (Hpk k r) v (σ *ᵥ fvec k r S.z' a) = 0 := by
      intro a; have := (hu a).2; rw [← hmv, ← Matrix.mulVec_mulVec, herm_m0_mulVec_invariant m₀ hmU] at this; exact this
    have hv3 : herm (Hpk k r) v ν' = 0 := by
      have := hvY (Fin.last r)
      rw [fvec_lastI, hσz] at this
      simp only [hYdef, YB, Matrix.cons_val_zero, B2x4.herm_smul_right, B2x4.herm_sub_right, hv2, sub_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exfalso; have := hd' (Fin.last r); simp at h
        rcases h with h | h
        · exact this h
        · exact hs.ne' h
      · rcases mul_eq_zero.1 h with h | h
        · exfalso; simp at h
          rcases h with h | h
          · exact hκ0.ne' h
          · exact hs.ne' h
        · exact h
    have hv4 : ∀ c : Fin r, herm (Hpk k r) v (es k r c) = 0 := by
      intro c
      have hbl : π.symm c.castSucc ≠ Fin.last r := by
        intro h; have h2 := congrArg π h; rw [π.apply_symm_apply, hB] at h2
        exact Fin.castSucc_ne_last c h2
      obtain ⟨b', hb'⟩ := (cast_or_last (π.symm c.castSucc)).resolve_left hbl
      have hpx : piX π b' = c := by
        apply Fin.castSucc_injective; rw [piX_spec π b' (hne b'), ← hb', π.apply_symm_apply]
      have := hvY b'.castSucc
      rw [fvec_cs, hσe] at this
      simp only [hYdef, YB, hpx, B2x4.herm_smul_right] at this
      rcases mul_eq_zero.1 this with h | h
      · exfalso; have := hd' b'.castSucc; simp at h; exact this h
      · exact h
    have hfix : σ *ᵥ v = v := by
      apply sig_fix Y v
      intro i
      rcases i with ((b | b) | i)
      · exact hv4 b
      · exact hv1 b
      · fin_cases i
        · simp [wB, B2x4.herm_smul_right, herm_neg_right, hv2]
        · simpa [wB] using hv3
    have hinv : (m₀ * σ)⁻¹ *ᵥ u = v := by
      have : (m₀ * σ) *ᵥ v = u := by rw [← Matrix.mulVec_mulVec, hfix, hmv]
      rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hγu, Matrix.one_mulVec]
    rw [hinv, ← hmv, orthoProj_m0_intertwine m₀ hmU hme hms hz hz' μ hμ.ne' hmz hzz0]

  ·
    intro x hx hxz hxν
    apply sig_fix Y x
    intro i
    rcases i with ((b | b) | i)
    · show herm (Hpk k r) x (es k r b) = 0
      rw [herm_es]; exact wb_eI hx b
    · show herm (Hpk k r) x (ee k r b) = 0
      rw [herm_ee]; exact wb_esI hx b
    · fin_cases i
      · simp [wB, B2x4.herm_smul_right, herm_neg_right, hxz]
      · simpa [wB] using hxν
  ·
    intro g hg hge hgz hgν
    apply smat_comm_Hpk _ _ _ g hg
    · intro i; rcases i with ((b | b) | i)
      · exact (hge b).1
      · exact (hge b).2
      · fin_cases i
        · exact hgz
        · exact hgν
    · intro i; rcases i with ((b | b) | i)
      · exact (hge b).2
      · exact (hge b).1
      · fin_cases i
        · simp [wB, Matrix.mulVec_smul, Matrix.mulVec_neg, hgz]
        · simpa [wB] using hgν
    · intro i
      simp only [hYdef]
      rcases i with ((b | b) | i)
      · simp only [YB]; (try split_ifs) <;> simp [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, (hge _).1, (hge _).2, hgz, hgν]
      · simp only [YB]; (try split_ifs) <;> simp [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, (hge _).1, (hge _).2, hgz, hgν]
      · fin_cases i <;> simp [YB, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, (hge _).1, (hge _).2, hgz, hgν]
end Formalism.FourierDecayAlt.P.Dx2.VV
