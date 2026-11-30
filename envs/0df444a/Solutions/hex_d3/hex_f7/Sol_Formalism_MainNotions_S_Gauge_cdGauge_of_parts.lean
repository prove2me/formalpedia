-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.cdGauge_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:30:15.0685+00:00
-- url     : https://prove2.me/submissions/f2e76724-2857-435a-ba69-6e95a9c2ce31

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_ef.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfA
import Theorems.hex_7e.hex_9a.Thm_Formalism_MainNotions_S_Gauge_exists_split
import Theorems.hex_60.hex_d6.Thm_Formalism_MainNotions_S_Gauge_cd_density
import Theorems.hex_22.hex_bc.Thm_Formalism_MainNotions_S_Gauge_cdScale_mass
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5b.hex_80.Thm_Formalism_MainNotions_S_Gauge_gauge_density_exists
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
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hcd : Formalism.BasicNotions.cdScaleTie D)
    (hD : ∀ {m : ℕ} (ε : Fin m → Bool), L1BallDensity ε) (hM : ∀ {m : ℕ} (ε : Fin m → Bool), L1BallMeasurable ε)
    (hL : ∀ {m P Q : ℕ} (ε : Fin m → Bool) (e : Fin P ⊕ Fin Q ≃ Fin m), LamVol ε e)
    (hS : ∀ {m P Q : ℕ} (ε : Fin m → Bool) (e : Fin P ⊕ Fin Q ≃ Fin m), SetEq ε e)
    (hU : ∀ {m P Q : ℕ} (ε : Fin m → Bool) (e : Fin P ⊕ Fin Q ≃ Fin m), UpqIn ε e)
    (n : ℕ) (ε : Fin n → Bool) : CdGauge D n ε := by
  obtain ⟨P, Q, e, h1, h2⟩ := exists_split ε
  obtain ⟨c, -, -, hcPQ, hcN⟩ := D.cd.trick P Q
  have hA := cd_density D hcd ε e h1 h2 (hD ε) (hM ε) (hL ε e) (hS ε e) hcPQ
  have hn : P + Q = n := by simpa using Fintype.card_congr e
  subst hn
  have h1t : ∀ i : Fin (P + Q),
      (fun _ : Fin (P + Q) => true) (Equiv.sumEmpty (Fin (P + Q)) (Fin 0) (Sum.inl i)) = true := fun _ => rfl
  have h2t : ∀ j : Fin 0,
      (fun _ : Fin (P + Q) => true) (Equiv.sumEmpty (Fin (P + Q)) (Fin 0) (Sum.inr j)) = false := fun j => j.elim0
  have hB := cd_density D hcd (fun _ : Fin (P + Q) => true) (Equiv.sumEmpty _ _) h1t h2t (hD _) (hM _) (hL _ _)
    (hS _ _) hcN
  have hmass := cdScale_mass D hcd (P + Q) (hU _ _)
  have hu := (gauge_density_exists _ ε).2
  have hv := (gauge_density_exists _ (fun _ : Fin (P + Q) => true)).2
  have hab : (D.s.cdScale (P + Q) ε : ℝ) * gaugeU ε =
      (D.s.cdScale (P + Q) (fun _ => true) : ℝ) * gaugeU (fun _ : Fin (P + Q) => true) := by
    have h := congrArg ENNReal.toReal (hA.symm.trans hB)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le, ENNReal.toReal_ofReal hv.le,
      ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  have hb0 : (D.s.cdScale (P + Q) (fun _ => true) : ℝ≥0∞) ≠ 0 := by
    intro h; rw [h, zero_mul] at hmass; exact zero_ne_one hmass
  have hb : (D.s.cdScale (P + Q) (fun _ => true) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.2 (ENNReal.coe_ne_zero.1 hb0)
  have hMe : Formalism.REAL.muG (fun _ : Fin (P + Q) => true) univ = (D.s.cdScale (P + Q) (fun _ => true) : ℝ≥0∞)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have hMr : (Formalism.REAL.muG (fun _ : Fin (P + Q) => true) univ).toReal =
      ((D.s.cdScale (P + Q) (fun _ => true) : ℝ))⁻¹ := by
    rw [hMe, ENNReal.toReal_inv, ENNReal.coe_toReal]
  unfold CdGauge muGauge
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hv.le), hMr, hab]
  field_simp
end Formalism.MainNotions.S.Gauge
