-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.h1alg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:51:44.132388+00:00
-- url     : https://prove2.me/submissions/cf9828b3-9aac-47c3-aaa0-44cb2c47783d

import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_b6.hex_76.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorSt
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Theorems.hex_eb.hex_f4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_eWL_eq
import Theorems.hex_ff.hex_81.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_ramOverZ_ne_zero
import Theorems.hex_b3.hex_e7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_prime_mem_iff
import Theorems.hex_b3.hex_6f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_domW_wtA
import Theorems.hex_e1.hex_e9.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_reduce_aux
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_cc.hex_e8.Thm_Formalism_L2_Pj_card_Lt1_le_finrank_mul
import Theorems.hex_62.hex_30.Thm_Formalism_L2_Pj_nuW_le_crude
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open H1algLink
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (D : D7) : H1algLinkStatement D := by
  intro hR hG L P Tp hK T h hinj EX H C2 A2 CR j hj hjm hE hS hMb hemb hH3 hRR hPP hnW hDF la y
  by_cases hg : ∃ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 T.Q.c.F) ∈ la.asIdeal
  · have hres : resCharOf la = D.host.g 0 ∨ resCharOf la = D.host.g 1 := by
      obtain ⟨i, hi⟩ := hg
      rw [prime_mem_iff la (D.host.g_prime i)] at hi
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    exact hG L P Tp hK T h hinj EX H C2 A2 CR j hj hjm hE hS hMb hemb hH3 hRR hPP hnW hDF la hres y
  have hg' : ∀ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 T.Q.c.F) ∉ la.asIdeal := fun i hi => hg ⟨i, hi⟩
  have hpins := h.toLawsCore.pins
  have hM : (T.Q.l.M : ℕ) = D.host.g 0 * D.host.g 1 := hpins.2.1.1
  have hfr : Module.finrank ℚ D.host.E = 2 * D.R.f := by
    rw [D.host.finrank_cmField]
    unfold Ranks.f Ranks.n
    ring
  have hrd : D.host.rdE ^ 2 = |(NumberField.discr D.host.E : ℝ)| ^ ((2 : ℝ) / Module.finrank ℚ D.host.E) := by
    show (|(NumberField.discr D.host.E : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ D.host.E : ℝ))) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  have hRR' : D.host.rdE ^ 2 / (4 * D.R.f) ≤ WeightFamilies.RRv D CR := by
    rw [hrd]
    rw [hfr] at hRR ⊢
    have e4 : (4 * (D.R.f : ℝ)) = 2 * ((2 * D.R.f : ℕ) : ℝ) := by push_cast; ring
    rw [e4]
    exact hRR
  have hPP' : ((2 * D.R.f * D.R.m : ℕ) : ℝ) ^ 3 ≤ WeightFamilies.PPv D L C2 A2 := by
    have h0 : (0 : ℝ) ≤ (2 * D.R.f * D.R.m : ℝ) ^ 4 * Tp.nWn := by positivity
    have h3 : (0 : ℝ) ≤ (2 * D.R.f * D.R.m : ℝ) ^ 3 := by positivity
    push_cast
    linarith
  have hqpos : 0 < WeightAlgebra.qq D := by
    unfold WeightAlgebra.qq
    exact lt_min (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  have hq0 : (0 : ℝ) < (WeightAlgebra.qq D : ℝ) := by exact_mod_cast hqpos
  have hqg : WeightAlgebra.qq D ≤ D.host.g 0 := min_le_left _ _
  have hg01 : D.host.g 0 ≤ D.host.g 0 * D.host.g 1 := Nat.le_mul_of_pos_right _ (D.host.g_prime 1).pos
  have hqle : (WeightAlgebra.qq D : ℝ) ≤ ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) := by exact_mod_cast hqg.trans hg01
  have hDF' : (WeightAlgebra.DF (lR Tp hK j) : ℝ) * 2 * Real.sqrt ((2 * D.R.f * D.R.m : ℕ) : ℝ) <
      ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) := by
    have h1 := hDF 0
    have h2 : (D.host.g 0 : ℝ) ≤ ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) := by exact_mod_cast hg01
    push_cast at h2 ⊢
    linarith
  have h4 : 4 * WeightAlgebra.DF (lR Tp hK j) + 4 ≤ D.host.g 0 * D.host.g 1 := by
    have hc := hH3.2.2.2.2.2
    have hd : (0 : ℝ) ≤ (WeightFamilies.dimY D j : ℝ) := Nat.cast_nonneg _
    have hf : (0 : ℝ) ≤ (WeightAlgebra.DF (lR Tp hK j) : ℝ) := Nat.cast_nonneg _
    have hr : (4 * (WeightAlgebra.DF (lR Tp hK j) : ℝ) + 2) ≤ (WeightAlgebra.qq D : ℝ) := by nlinarith
    have hn : 4 * WeightAlgebra.DF (lR Tp hK j) + 2 ≤ WeightAlgebra.qq D := by exact_mod_cast hr
    have h2 : WeightAlgebra.qq D * 2 ≤ D.host.g 0 * D.host.g 1 :=
      Nat.mul_le_mul hqg (D.host.g_prime 1).two_le
    omega
  let _ := T.Q.H.starRing
  have hr : (T.Q.Dw j).p + (T.Q.Dw j).q = D.R.r := by
    rw [(hpins.2.2.2 j hj).1, (hpins.2.2.2 j hj).2.1]
    have := hj.1; have := hj.2
    simp only [Ranks.sigW, Ranks.r]; omega
  have hn : Fintype.card (Lt1 (T.Q.Dw j)) ≤ Tp.nWn := by
    refine card_Lt1_le_finrank_mul.trans ?_
    rw [hfr, hr]
    have : 2 * D.R.f * D.R.r ≤ D.R.f * D.R.r * (D.R.r + 1) := by
      rcases Nat.eq_zero_or_pos D.R.r with h0 | h0
      · simp [h0]
      · calc 2 * D.R.f * D.R.r = D.R.f * D.R.r * 2 := by ring
          _ ≤ D.R.f * D.R.r * (D.R.r + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hfin := nuW_le_crude hE hS la T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn (domW_wtA _ _) hn
  have hne_top : nuW (T.Q.Xo j) T.Q.c la T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hfin
    rcases le_total (0 : EReal) (crudeBd la (DF (T.Q.Dw j) (wtA (lR Tp hK j))) : EReal) with h0 | h0
    · rw [max_eq_right h0]; exact EReal.coe_ne_top _
    · rw [max_eq_left h0]; exact EReal.zero_ne_top
  have hne_bot : nuW (T.Q.Xo j) T.Q.c la T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_max_left _ _)
  have hcoe : nuW (T.Q.Xo j) T.Q.c la T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn =
      (((nuW (T.Q.Xo j) T.Q.c la T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  have he : (eWL (recB h.toLawsCore).KO la : ℝ) = ramOverZ la := by exact_mod_cast eWL_eq la
  have hr0 : (ramOverZ la : ℝ) ≠ 0 := by exact_mod_cast ramOverZ_ne_zero la
  have hnus : (runOf Tp hK (recB h.toLawsCore) hinj EX (nuWWOf T Tp hK) j).nus la =
      (nuW (T.Q.Xo j) T.Q.c la T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn).toReal + (ramOverZ la : ℝ) * clOf (lR Tp hK j) la := by
    show nusOf (recB h.toLawsCore) (lR Tp hK j) (nuWWOf T Tp hK j) la = _
    unfold nusOf
    split
    · next hh => exact absurd hh hg
    · rw [he]
      unfold nuWWOf
      rw [reduce_aux _ _ _ hr0]
      rfl
  obtain ⟨T', io, e, ho, z, hz, eta, heta, hq⟩ := (show T.PtA j la from y).2
  have key := hR L P Tp hK T h hinj EX (nuWWOf T Tp hK) j hj (WeightFamilies.RRv D CR) (WeightFamilies.PPv D L C2 A2) (WeightAlgebra.qq D)
    hjm hE hM hRR' hPP' hq0 hqle hDF' h4 la hg' y T' io e ho z hz eta heta hq
  have hle1 : nuLoc z e T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn ≤
      nuW (T.Q.Xo j) T.Q.c la T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn :=
    le_max_of_le_right (le_iSup_of_le T' (le_iSup_of_le io (le_iSup_of_le e (le_iSup_of_le ho
      (le_iSup_of_le z (le_iSup_of_le hz le_rfl))))))
  refine key.trans ((add_le_add hle1 le_rfl).trans (le_of_eq ?_))
  rw [hcoe, ← EReal.coe_add, hnus]
  congr 1
  unfold WeightAlgebra.cc
  ring
end Formalism.MainNotions.ModuliIntegralCharts.H1
