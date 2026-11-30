-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.keeps_coordChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:43:35.084668+00:00
-- url     : https://prove2.me/submissions/4d116f92-9d8d-4c11-be68-83c469c912f8

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_63.hex_63.Thm_GlobalTheory_Proof_DirectionalDerivative_exists_lamHom
import Theorems.hex_19.hex_8e.Thm_GlobalTheory_Proof_DirectionalDerivative_keeps_smul
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_Proof_DirectionalDerivative_keeps_mmM
import Theorems.hex_fd.hex_33.Thm_GlobalTheory_Proof_DirectionalDerivative_exists_smul_mem_homL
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
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
  {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution (M : IntermediateField ℚ ℂ) [NumberField M] (hM : ∀ τ x, embT D τ x ∈ M)
    (dg : D.what₂.Tau → ℂ) (hdg : ∀ τ, ∃ s : M, (s : ℂ) = dg τ ∧ ellT D M τ = Submodule.span (𝓞 M) {s})
    (c0 : D.what₂.Tau → ℂ_[p]) (hc0 : ∀ τ, ‖c0 τ‖ = 1) (hL : L.FG)
    {P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E} {P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E}
    (hP : ∀ τ, LocBasisW D (tauEmb D lam τ) L (P τ)) (hP' : ∀ τ, LocBasisW D (tauEmb D lam τ) L' (P' τ))
    (x : (Bool × G.HH D) × Fin N × Fin N') :
    Keeps D lam (YYl D L L') fun k => coordChange D lam (fun τ => c0 τ * lamC lam (dg τ)) P P' k x := by
  classical
  set τ := tauPl D x.1 with hτ
  obtain ⟨ρ, hρ⟩ := exists_lamHom lam (embT D τ)
  have hρ' : tauEmb D lam τ = ρ := funext hρ
  obtain ⟨s, hs, hA⟩ := exists_smul_mem_homL D ρ hL (hρ' ▸ hP τ) (hρ' ▸ hP' τ) x.2.1 x.2.2
  obtain ⟨g, hg, hell⟩ := hdg τ
  have hm : g ∈ ellT D M τ := hell ▸ Submodule.mem_span_singleton_self g
  have hk := keeps_mmM D lam M hM hA (Submodule.mem_comap.1 hm)
  have hs0 : ρ s ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs
    exact zero_ne_one hs
  have hn : ‖c0 τ * (ρ s)⁻¹‖ ≤ 1 := by rw [norm_mul, norm_inv, hs, hc0]; simp
  have hinv : ((P τ).map ρ)⁻¹ = ((P τ)⁻¹).map ρ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit (hP τ).1), Matrix.map_one _ (map_zero ρ) (map_one ρ)]
  convert keeps_smul D lam _ hn hk using 2 with k
  obtain ⟨τ', i, j⟩ := k
  simp only [coordChange, Pi.smul_apply, smul_eq_mul, LinearMap.single_apply, ← hτ]
  split_ifs with h
  · subst h
    simp only [Pi.single_eq_same, hg, vecY, hρ', hinv, Matrix.map_apply, Matrix.of_apply, map_mul]
    field_simp
  · rw [Pi.single_eq_of_ne' h]
    have : lamC lam 0 = 0 := by rw [lamC, dif_pos (zero_mem _)]; exact map_zero lam
    simp [this]
end GlobalTheory.Proof.DirectionalDerivative
