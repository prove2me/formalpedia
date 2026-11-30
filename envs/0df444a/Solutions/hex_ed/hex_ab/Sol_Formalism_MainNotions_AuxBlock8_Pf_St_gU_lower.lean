-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.gU_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:08:25.450992+00:00
-- url     : https://prove2.me/submissions/959012ed-8c4b-4663-9cf1-8bade38e93ea

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_a5.hex_81.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_ask_add_Mn
import Theorems.hex_54.hex_b5.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_odd_top
import Theorems.hex_86.hex_f2.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_gam_bounds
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
open Classical
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) (K : Consts) (P : ParameterChoice' D L) {a b : HH D → ℤ} (hW : InWin L a b) {p : ℕ}
    (hp : p.Prime) (hlg : 1 ≤ Real.logb p (2 * L.sc.a)) {j : ℕ} (hj : j ∈ SizeData₂.lifts D) (t0 : HH D) :
    (∑ s ∈ topsOn X p t0, askP X a b p j s) +
      (∑ s ∈ (topsOn X p t0).filter (fun s => IsV X p s), Mn X a b p j s) -
      (Nv X p t0 : ℝ) * (3 * cG L * Real.logb p (2 * L.sc.a)) ≤ gU X K a b p j t0 + dl X K p t0 := by
  unfold gU Nv
  set T := topsOn X p t0 with hT
  set lgc := 3 * cG L * Real.logb p (2 * L.sc.a) with hlgc
  have hTT : ∀ s ∈ T, s ∈ D.host.TT := fun s hs => (Finset.mem_filter.1 hs).1
  obtain ⟨_, _, _, hc, _⟩ := base P
  obtain ⟨hg0, hg1⟩ := gam_bounds hp
  have hcl : cG L ≤ cG L * Real.logb p (2 * L.sc.a) := le_mul_of_one_le_right hc hlg
  have hgc : gam p * (2 * cG L) ≤ lgc := by
    have : gam p * (2 * cG L) ≤ 1 * (2 * cG L) := mul_le_mul_of_nonneg_right hg1 (by linarith)
    rw [hlgc]
    linarith
  have hE : ∀ s ∈ T.filter (fun s => IsV X p s),
      askP X a b p j s + Mn X a b p j s - lgc ≤ gam p * al L a s := by
    intro s hs
    have h1 := ask_add_Mn X P hW hp j (hTT s (Finset.mem_filter.1 hs).1)
    unfold al
    rw [mul_sub]
    linarith
  have hO : ∀ s ∈ T.filter (fun s => ¬ IsV X p s), askP X a b p j s - lgc ≤ gam p * al L a s -
      ∑' e : ℕ, (if Odd e then min (al L a s / (p : ℝ) ^ e) (capU X b p j s e) else 0) := by
    intro s hs
    exact odd_top X P hW hp hj (hTT s (Finset.mem_filter.1 hs).1)
  have sE := Finset.sum_le_sum hE
  have sO := Finset.sum_le_sum hO
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at sE sO
  have a1 := Finset.sum_filter_add_sum_filter_not T (fun s => IsV X p s) (fun s => askP X a b p j s)
  have a2 := Finset.sum_filter_add_sum_filter_not T (fun s => IsV X p s) (fun s => gam p * al L a s)
  have a4 := Finset.sum_filter_add_sum_filter_not T (fun s => IsV X p s) (fun _ => lgc)
  have a5 : ∑ _s ∈ T, lgc = (T.card : ℝ) * lgc := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.mul_sum]
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.St
