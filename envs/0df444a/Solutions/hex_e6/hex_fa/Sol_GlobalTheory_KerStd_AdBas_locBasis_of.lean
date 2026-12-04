-- Prove2me | solution 1 for GlobalTheory.KerStd.AdBas.locBasis_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:22:33.153983+00:00
-- url     : https://prove2.me/submissions/a101ac52-27f0-4d9d-8968-fc726b091869

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Theorems.hex_ea.hex_30.Thm_GlobalTheory_KerStd_AdBas_exists_intBasis
import Theorems.hex_57.hex_c2.Thm_GlobalTheory_KerStd_AdBas_span_top
import Theorems.hex_ef.hex_d2.Thm_GlobalTheory_KerStd_AdBas_int_sum
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6e.hex_37.Thm_GlobalTheory_JetTieCompare_exists_common_denom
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.AdBas
open GlobalTheory.JetTieCompare
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.KerStd.AdBas
theorem _root_.solution (D : D7) (ρ : D.host.E →+* ℂ_[p]) {N : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (hfg : L.FG) (P : Matrix (Fin N) (Fin N) D.host.E) (h1 : (P.map ρ).det ≠ 0)
    (h2 : ∀ x ∈ L, ∀ a, ‖((P.map ρ)⁻¹.mulVec fun i => ρ (x i)) a‖ ≤ 1)
    (h3 : ∀ a, ∃ (n : ℕ) (r : Fin n → ℂ_[p]) (x : Fin n → Fin N → D.host.E), (∀ k, ‖r k‖ ≤ 1) ∧ (∀ k, x k ∈ L) ∧
      ∀ i, (P.map ρ) i a = ∑ k, r k * ρ (x k i)) :
    LocBasisW D ρ L P := by
  classical
  have hdetP : P.det ≠ 0 := by
    intro h; apply h1
    rw [← RingHom.mapMatrix_apply, ← ρ.map_det, h, map_zero]
  have hmv : ∀ (M : Matrix (Fin N) (Fin N) D.host.E) (y : Fin N → D.host.E),
      (fun i => ρ ((M.mulVec y) i)) = (M.map ρ).mulVec (fun b => ρ (y b)) :=
    fun M y => funext fun i => ρ.map_mulVec M y i
  refine ⟨hdetP, fun a => ?_, fun x hx => ?_⟩
  · obtain ⟨Q, hQdet, hQL, hQc⟩ := exists_intBasis D ρ L hfg (span_top D ρ L P h1 h3)
    have hQρ : (Q.map ρ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← ρ.map_det]; exact (map_ne_zero ρ).2 hQdet
    set z := Q⁻¹.mulVec (P.transpose a) with hz
    have hPz : P.transpose a = Q.mulVec z := by
      rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hQdet), Matrix.one_mulVec]
    obtain ⟨n, r, x, hr, hx, hP⟩ := h3 a
    choose c hc hxc using fun k => hQc (x k) (hx k)
    have hzρ : (fun b => ρ (z b)) = fun b => ∑ k, r k * ρ (c k b) := by
      have e1 : (Q.map ρ).mulVec (fun b => ρ (z b)) = (Q.map ρ).mulVec (fun b => ∑ k, r k * ρ (c k b)) := by
        rw [← hmv, ← hPz]
        funext i
        have := hP i
        rw [Matrix.map_apply] at this
        change ρ (P i a) = _
        rw [this]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hxc k]
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Matrix.map_apply]
        exact Finset.sum_congr rfl fun b _ => by ring
      have := congrArg (fun v => (Q.map ρ)⁻¹.mulVec v) e1
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hQρ), Matrix.one_mulVec] using this
    have hzi : ∀ b, ‖ρ (z b)‖ ≤ 1 := fun b => by
      rw [congrFun hzρ b]
      exact int_sum _ _ hr fun k => hc k b
    obtain ⟨s, m, hs, hm⟩ := exists_common_denom ρ z hzi
    refine ⟨s, hs, ?_⟩
    have : s • P.transpose a = ∑ b, m b • Q.transpose b := by
      rw [hPz]
      funext k
      rw [Finset.sum_apply]
      change (s : D.host.E) * (∑ b, Q k b * z b) = ∑ b, (m b : D.host.E) * Q k b
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← hm b]; ring
    rw [this]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hQL b)
  · set y := P⁻¹.mulVec x with hy
    have hPy : x = P.mulVec y := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdetP), Matrix.one_mulVec]
    have hyi : ∀ b, ‖ρ (y b)‖ ≤ 1 := fun b => by
      have h := h2 x hx b
      have e : (fun i => ρ (x i)) = (P.map ρ).mulVec (fun b => ρ (y b)) := by
        conv_lhs => rw [hPy]
        exact hmv P y
      rw [e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit h1), Matrix.one_mulVec] at h
      exact h
    obtain ⟨s, m, hs, hm⟩ := exists_common_denom ρ y hyi
    refine ⟨s, hs, m, ?_⟩
    conv_lhs => rw [hPy]
    funext k
    rw [Finset.sum_apply]
    change (s : D.host.E) * (∑ b, P k b * y b) = ∑ b, (m b : D.host.E) * P k b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← hm b]; ring
end GlobalTheory.KerStd.AdBas
