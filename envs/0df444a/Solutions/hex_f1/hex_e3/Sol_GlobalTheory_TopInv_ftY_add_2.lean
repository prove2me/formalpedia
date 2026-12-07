-- Prove2me | solution 2 for GlobalTheory.TopInv.ftY_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:06.547082+00:00
-- url     : https://prove2.me/submissions/5d873773-830f-47a9-9857-c045f04cee3e

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_27.hex_7d.Thm_GlobalTheory_TopInv_intAt_add_iff
import Theorems.hex_8d.hex_0f.Thm_GlobalTheory_TopInv_intAt_nat
import Theorems.hex_26.hex_cc.Thm_GlobalTheory_TopInv_intAt_div_pow_le
import Theorems.hex_0f.hex_43.Thm_GlobalTheory_TopInv_psi_shift
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_TopInv_qOf_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
open Classical
namespace GlobalTheory.TopInv
theorem _root_.solution (hc : cst.Ok) (P : rowSG Pr sel mu) (hD : P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P) {n : ℕ}
    (η ζ : Sp X.E n →ₗ[X.E] X.E) (y : Sp X.E n)
    (hζ : ∀ i, IntAt P.1 (ζ (Pi.single i 1) / (qOf P.1 : X.E) ^ cst.B))
    (hy : ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 1 else cst.M) * y i)) :
    ftY sel mu cst P (η + ζ) y = ftY sel mu cst P η y := by
  have hq0 := qOf_ne P.1
  have h0 : ∀ i, IntAt P.1 (ζ (Pi.single i 1)) := fun i => by
    simpa using intAt_div_pow_le hq0 (Nat.zero_le _) (hζ i)
  have h1 : ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * ζ (Pi.single i 1)) := fun i => by
    simpa using (intAt_nat (P := P.1) (qOf P.1 ^ cst.M)).mul (h0 i)
  unfold ftY
  have e1 : (∀ i : Fin n, IntAt P.1 ((η + ζ) (Pi.single i 1))) ↔ ∀ i : Fin n, IntAt P.1 (η (Pi.single i 1)) := by
    exact forall_congr' fun i => intAt_add_iff (h0 i)
  have e2 : (∀ i : Fin n, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * (η + ζ) (Pi.single i 1))) ↔
      ∀ i : Fin n, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * η (Pi.single i 1)) := by
    refine forall_congr' fun i => ?_
    rw [LinearMap.add_apply, mul_add, intAt_add_iff (h1 i)]
  simp only [e1, e2]
  by_cases hP : P.1 ∈ Pr.vGs
  · simp only [if_pos hP] at hy ⊢
    split_ifs with h
    · exact psi_shift hq0 (cst.psi P) (cst.D P) 0 1 (by simpa using hc.D_pos P) (hc.psi_add P) (hc.psi_int P) η ζ y _
        (by simpa using h) (fun i => intAt_div_pow_le hq0 hc.B_pos (hζ i)) hy
    · rfl
  · simp only [if_neg hP] at hy ⊢
    split_ifs with h
    · rw [psi_shift hq0 (cst.psi P) (cst.D P) cst.M cst.M (by have := hD hP; omega) (hc.psi_add P) (hc.psi_int P) η ζ y _
        h (fun i => intAt_div_pow_le hq0 hc.M_le_B (hζ i)) hy]
    · rfl
end GlobalTheory.TopInv
