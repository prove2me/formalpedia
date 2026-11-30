-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lowest_unit_cayley_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:23:55.558489+00:00
-- url     : https://prove2.me/submissions/660c16cf-83ac-4343-ac91-5a7655e140e4

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_3f.hex_3e.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_stable
import Theorems.hex_46.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_map_of_intertwiner
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H))
    (P P' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hP : IsCayleyU k r ε P) (hP' : IsCayleyU k r ε P')
    (hrep : IsURepOn (UJset ε) (fun g => σ (P⁻¹ * g * P))) (w : H)
    (hw : IsLowUnit ε lam (fun g => σ (P'⁻¹ * g * P')) w) : IsLowUnit ε lam (fun g => σ (P⁻¹ * g * P)) w := by
  obtain ⟨⟨-, hPJ⟩, hPu⟩ := hP
  obtain ⟨⟨-, hPJ'⟩, hPu'⟩ := hP'
  have hP1 : P.conjTranspose * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hPu
  have hP2 : P * P.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hPu
  have hP1' : P'.conjTranspose * P' = 1 := Matrix.mem_unitaryGroup_iff'.mp hPu'
  have hP2' : P' * P'.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hPu'
  have hPi : P⁻¹ = P.conjTranspose := Matrix.inv_eq_left_inv hP1
  have hPi' : P'⁻¹ = P'.conjTranspose := Matrix.inv_eq_left_inv hP1'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P' * P.conjTranspose := ⟨_, rfl⟩
  have hQh : Q.conjTranspose = P * P'.conjTranspose := by
    rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQ1 : Q.conjTranspose * Q = 1 := by
    rw [hQh, hQ]
    calc P * P'.conjTranspose * (P' * P.conjTranspose)
        = P * (P'.conjTranspose * P') * P.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP1', Matrix.mul_one, hP2]
  have hQ2 : Q * Q.conjTranspose = 1 := by
    rw [hQh, hQ]
    calc P' * P.conjTranspose * (P * P'.conjTranspose)
        = P' * (P.conjTranspose * P) * P'.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP1, Matrix.mul_one, hP2']
  have hEq : P.conjTranspose * Formalism.REAL.Jm ε * P = P'.conjTranspose * Formalism.REAL.Jm ε * P' := by
    rw [hPJ, hPJ']
  have hQJ : Q * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * Q := by
    rw [hQ]
    calc P' * P.conjTranspose * Formalism.REAL.Jm ε
        = P' * (P.conjTranspose * Formalism.REAL.Jm ε * P) * P.conjTranspose := by
          simp only [Matrix.mul_assoc, hP2, Matrix.mul_one]
      _ = P' * (P'.conjTranspose * Formalism.REAL.Jm ε * P') * P.conjTranspose := by rw [hEq]
      _ = Formalism.REAL.Jm ε * (P' * P.conjTranspose) := by
          simp only [← Matrix.mul_assoc, hP2', Matrix.one_mul]
  have KinU : ∀ g ∈ Formalism.REAL.Kset ε, g ∈ UJset ε := by
    intro g hg
    obtain ⟨hu, hc⟩ := hg
    have hu1 : g.conjTranspose * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    show Formalism.REAL.inUJ ε g
    unfold Formalism.REAL.inUJ
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have Kstar : ∀ g ∈ Formalism.REAL.Kset ε, g.conjTranspose ∈ Formalism.REAL.Kset ε := by
    intro g hg
    obtain ⟨hu, hc⟩ := hg
    have hu1 : g.conjTranspose * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    have hu2 : g * g.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hu
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact hu1), ?_⟩
    calc g.conjTranspose * Formalism.REAL.Jm ε
        = g.conjTranspose * Formalism.REAL.Jm ε * (g * g.conjTranspose) := by rw [hu2, Matrix.mul_one]
      _ = g.conjTranspose * (Formalism.REAL.Jm ε * g) * g.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = g.conjTranspose * (g * Formalism.REAL.Jm ε) * g.conjTranspose := by rw [← hc]
      _ = g.conjTranspose * g * Formalism.REAL.Jm ε * g.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε * g.conjTranspose := by rw [hu1, Matrix.one_mul]
  have UJmul : ∀ a ∈ UJset ε, ∀ b ∈ UJset ε, a * b ∈ UJset ε := by
    intro a ha b hb
    have ha' : Formalism.REAL.inUJ ε a := ha
    have hb' : Formalism.REAL.inUJ ε b := hb
    show Formalism.REAL.inUJ ε (a * b)
    unfold Formalism.REAL.inUJ at ha' hb' ⊢
    rw [Matrix.conjTranspose_mul]
    calc b.conjTranspose * a.conjTranspose * Formalism.REAL.Jm ε * (a * b)
        = b.conjTranspose * (a.conjTranspose * Formalism.REAL.Jm ε * a) * b := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε := by rw [ha', hb']
  have hQK : Q ∈ Formalism.REAL.Kset ε := ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose]
      exact hQ2), hQJ⟩
  have hQhK : Q.conjTranspose ∈ Formalism.REAL.Kset ε := Kstar Q hQK
  have hQU : Q ∈ UJset ε := KinU Q hQK
  have hQhU : Q.conjTranspose ∈ UJset ε := KinU _ hQhK
  have hmul : ∀ a ∈ UJset ε, ∀ b ∈ UJset ε,
      σ (P⁻¹ * (a * b) * P) = (σ (P⁻¹ * a * P)).comp (σ (P⁻¹ * b * P)) :=
    fun a ha b hb => hrep.1.2 a ha b hb
  have hone : σ (P⁻¹ * 1 * P) = 1 := hrep.1.1
  have hUV : ∀ v, σ (P⁻¹ * Q * P) (σ (P⁻¹ * Q.conjTranspose * P) v) = v := by
    intro v
    have h := hmul Q hQU _ hQhU
    rw [hQ2, hone] at h
    have h' := congrArg (fun F : H →L[ℂ] H => F v) h
    simpa using h'.symm
  have hVU : ∀ v, σ (P⁻¹ * Q.conjTranspose * P) (σ (P⁻¹ * Q * P) v) = v := by
    intro v
    have h := hmul _ hQhU Q hQU
    rw [hQ1, hone] at h
    have h' := congrArg (fun F : H →L[ℂ] H => F v) h
    simpa using h'.symm
  have hconj : ∀ g, P'⁻¹ * g * P' = P⁻¹ * (Q.conjTranspose * g * Q) * P := by
    intro g
    rw [hPi, hPi', hQh, hQ]
    calc P'.conjTranspose * g * P'
        = (P.conjTranspose * P) * P'.conjTranspose * g * P' * (P.conjTranspose * P) := by
          rw [hP1, Matrix.one_mul, Matrix.mul_one]
      _ = P.conjTranspose * (P * P'.conjTranspose * g * (P' * P.conjTranspose)) * P := by
          simp only [Matrix.mul_assoc]
  have hint : ∀ g ∈ Formalism.REAL.Kset ε, ∀ v,
      σ (P⁻¹ * g * P) (σ (P⁻¹ * Q * P) v) = σ (P⁻¹ * Q * P) (σ (P'⁻¹ * g * P') v) := by
    intro g hg v
    have hgU := KinU g hg
    have h1 := hmul Q hQU _ (UJmul _ (UJmul _ hQhU _ hgU) _ hQU)
    have h2 := hmul g hgU Q hQU
    have e : Q * (Q.conjTranspose * g * Q) = g * Q := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
    rw [e] at h1
    rw [hconj g]
    have h1' := congrArg (fun F : H →L[ℂ] H => F v) h1
    have h2' := congrArg (fun F : H →L[ℂ] H => F v) h2
    simp only [ContinuousLinearMap.comp_apply] at h1' h2'
    rw [← h1', h2']
  obtain ⟨hn, hwm⟩ := hw
  refine ⟨hn, ?_⟩
  have hUw := lowest_K_type_map_of_intertwiner ε lam (fun g => σ (P⁻¹ * g * P)) (fun g => σ (P'⁻¹ * g * P'))
    (σ (P⁻¹ * Q * P)) (σ (P⁻¹ * Q.conjTranspose * P)) hUV hVU hint w hwm
  have hback := lowest_K_type_stable ε lam (fun g => σ (P⁻¹ * g * P)) _ hQhK _ hUw
  simpa only [hVU] using hback
end Formalism.MainNotions.BridgeLemma
