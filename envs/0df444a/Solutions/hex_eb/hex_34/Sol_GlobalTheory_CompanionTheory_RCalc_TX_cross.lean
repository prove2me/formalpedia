-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.TX_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:40.678782+00:00
-- url     : https://prove2.me/submissions/e12a06a7-79a6-4e12-bed7-ef5e9b037d3f

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Theorems.hex_b7.hex_8e.Thm_GlobalTheory_CompanionTheory_RCalc_eps_mul_self
import Theorems.hex_44.hex_42.Thm_GlobalTheory_CompanionTheory_RCalc_eps_mul_not
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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


section
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
namespace GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
section Pw
variable {A : Type*} [Ring A]
end Pw
section Lie
variable {A : Type*} [Ring A] [Algebra ℂ A]
private theorem quad' (ε : ℂ) (hε : ε * ε = -1) (a b c d Z W : A) (h1 : a * c - c * a = Z) (h2 : a * d - d * a = W)
    (h3 : b * c - c * b = W) (h4 : b * d - d * b = -Z) :
    ((1 / 2 : ℂ) • (a + ε • b)) * ((1 / 2 : ℂ) • (c + (-ε) • d)) - ((1 / 2 : ℂ) • (c + (-ε) • d)) * ((1 / 2 : ℂ) • (a + ε • b)) = 0 := by
  have key : ((1 / 2 : ℂ) • (a + ε • b)) * ((1 / 2 : ℂ) • (c + (-ε) • d)) - ((1 / 2 : ℂ) • (c + (-ε) • d)) * ((1 / 2 : ℂ) • (a + ε • b)) =
      (1 / 4 : ℂ) • ((a * c - c * a) - ε • (a * d - d * a) + ε • (b * c - c * b) - (ε * ε) • (b * d - d * b)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_smul, smul_add, smul_sub]
    module
  rw [key, h1, h2, h3, h4, hε]
  module
variable {D : Mat n →+ A}
private theorem four (hb : ∀ X Y, D X * D Y - D Y * D X = D (X * Y - Y * X)) (X Y : Mat n) :
    D X * D Y - D Y * D X = D (X * Y - Y * X) ∧
    D X * D (Complex.I • Y) - D (Complex.I • Y) * D X = D (Complex.I • (X * Y - Y * X)) ∧
    D (Complex.I • X) * D Y - D Y * D (Complex.I • X) = D (Complex.I • (X * Y - Y * X)) ∧
    D (Complex.I • X) * D (Complex.I • Y) - D (Complex.I • Y) * D (Complex.I • X) = - D (X * Y - Y * X) := by
  refine ⟨hb _ _, ?_, ?_, ?_⟩
  · rw [hb]; congr 1; simp [smul_sub]
  · rw [hb]; congr 1; simp [smul_sub]
  · rw [hb, ← map_neg]; congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, smul_sub]
    simp only [neg_smul, one_smul]
    abel
end Lie
section Inv
variable {A : Type*} [Ring A] [Algebra ℂ A] {D : Mat n →+ A}
end Inv
end GlobalTheory.CompanionTheory.RCalc
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {D : Mat n →+ A}
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (hb : ∀ X Y, D X * D Y - D Y * D X = D (X * Y - Y * X)) (s : Bool) (X Y : Mat n) :
    Commute (TX D s X) (TX D (!s) Y) := by
  obtain ⟨h1, h2, h3, h4⟩ := four hb X Y
  have := quad' (eps s) (eps_mul_self s) _ _ _ _ _ _ h1 h2 h3 h4
  rw [← eps_mul_not] at this
  exact sub_eq_zero.mp this
end GlobalTheory.CompanionTheory.RCalc
