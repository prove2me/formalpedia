-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dec_sigLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:44:03.431827+00:00
-- url     : https://prove2.me/submissions/c8b03d5b-9789-4875-b97a-a4c702f85783

import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Theorems.hex_5b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_formulaF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) {h : ℝ}
    (hdec : ∀ (k : S7.KG ε) (X : Matrix (Fin n) (Fin n) ℂ), inP ε X →
      ‖Ψ (S7.toMK k * NormedSpace.exp X)‖ ≤
        Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))))
    (k : S7.KG ε) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inP ε X) (v v' : T.V) :
    ‖inner ℂ (uniformisationL2 ε Ψ v₀ v') (rreg ε (S7.toMK k * NormedSpace.exp X) (uniformisationL2 ε Ψ v₀ v))‖ ≤
      ‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 * ‖v'‖ * ‖v‖ *
        Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))) := by
  have hg : S7.toMK k * NormedSpace.exp X ∈ UJset ε := by
    show inUJ ε _
    unfold inUJ
    rw [Matrix.conjTranspose_mul]

    have hJJ : Jm ε * Jm ε = 1 := by
      ext i j
      simp only [Jm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> norm_num
    have hinv : (Jm ε)⁻¹ = Jm ε := Matrix.inv_eq_left_inv hJJ
    have hU : IsUnit (Jm ε) := ⟨⟨Jm ε, Jm ε, hJJ, hJJ⟩, rfl⟩

    have hXJ : Xᴴ = Jm ε * (-X) * (Jm ε)⁻¹ := by
      have h0 : Xᴴ * Jm ε = -(Jm ε * X) := eq_neg_of_add_eq_zero_left hX.1
      rw [hinv]
      calc Xᴴ = Xᴴ * Jm ε * Jm ε := by rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]
        _ = Jm ε * (-X) * Jm ε := by rw [h0, Matrix.mul_neg, Matrix.neg_mul]
    have hE : (NormedSpace.exp X)ᴴ * Jm ε * NormedSpace.exp X = Jm ε := by
      rw [← Matrix.exp_conjTranspose, hXJ, Matrix.exp_conj _ _ hU, hinv,
        Matrix.mul_assoc (Jm ε * NormedSpace.exp (-X)) (Jm ε) (Jm ε), hJJ, Matrix.mul_one,
        Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
        neg_add_cancel, NormedSpace.exp_zero, Matrix.mul_one]
    have hk : (S7.toMK k)ᴴ * Jm ε * S7.toMK k = Jm ε := by
      first
        | exact (k : S7.UJ ε).2
        | exact (k : S7.UJ ε).prop
        | (simp only [S7.toMK]; exact (k : S7.UJ ε).2)
        | (unfold S7.toMK; clear * - k; done)
    calc (NormedSpace.exp X)ᴴ * (S7.toMK k)ᴴ * Jm ε * (S7.toMK k * NormedSpace.exp X)
        = (NormedSpace.exp X)ᴴ * ((S7.toMK k)ᴴ * Jm ε * S7.toMK k) * NormedSpace.exp X := by
          simp only [Matrix.mul_assoc]
      _ = Jm ε := by rw [hk, hE]
  rw [formulaF hgap hP hv₀ hg v v', norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h1 : ‖inner ℂ v' (Ψ (S7.toMK k * NormedSpace.exp X) v)‖ ≤
      ‖v'‖ * (Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))) * ‖v‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((Ψ _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hdec k X hX) (norm_nonneg _))
  calc ‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 * ‖inner ℂ v' (Ψ (S7.toMK k * NormedSpace.exp X) v)‖
      ≤ ‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 * (‖v'‖ * (Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.DS
