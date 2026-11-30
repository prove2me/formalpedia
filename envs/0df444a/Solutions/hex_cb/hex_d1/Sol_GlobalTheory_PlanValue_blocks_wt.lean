-- Prove2me | solution 1 for GlobalTheory.PlanValue.blocks_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:01.945834+00:00
-- url     : https://prove2.me/submissions/6e9bf9fa-4692-4bf7-8e21-188f0737b6bf

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBoundStatement
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypings
import Definitions.hex_b0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocks
import Theorems.hex_0e.hex_9e.Thm_GlobalTheory_PlanValue_bg_add
import Theorems.hex_72.hex_01.Thm_GlobalTheory_PlanValue_rk_le
import Theorems.hex_b2.hex_2a.Thm_GlobalTheory_PlanValue_sum_supp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.PlanValue
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
namespace GlobalTheory.PlanValue
theorem _root_.solution {W : ZMod d → ℕ} (X : RowData C V d I J) (hX : X.Alt) (p : Plan V.l d W)
    (ga : Fin 2 → ZMod d → ℕ → ℕ) (K : ℕ) (hK : X.n + (X.j + X.j') ≤ K)
    (hs : ∀ g a k, ga g a k ≠ 0 → 1 ≤ k ∧ k ≤ X.rkF g a) (hm : ∀ a, ga (RF.bg a) a X.n = W a)
    (g : Fin 2) (a : ZMod d) (k : ℕ) :
    ((blocks X p ga K).map fun q => q.1.wt X g a k).sum = ga g a k := by
  simp only [blocks, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
    Finset.sum_map_toList, Function.comp_def, RF.GlobalTheory.wt]
  rw [sum_supp p (fun b i y => (if g = RF.bg b ∧ a = b ∧ k = X.n then V.l ^ i * y else 0) +
    (if g = 1 - RF.bg b ∧ a = b + (i : ZMod d) ∧ k = X.n then y else 0)) (fun _ _ => by simp)]
  have hmon : ∀ g', (if g = g' ∧ 1 ≤ k ∧ k ≤ min K (X.rkF g' a) then rst X.n ga g' a k else 0) =
      if g = g' then rst X.n ga g a k else 0 := by
    intro g'
    by_cases hg : g = g'
    · subst hg
      have := rk_le X g a
      by_cases h0 : ga g a k = 0
      · simp [rst, h0]
      · have := hs g a k h0
        rw [if_pos ⟨rfl, by omega, by omega⟩, if_pos rfl]
    · simp [hg]
  have hmon2 : (if g = 0 then rst X.n ga g a k else 0) + (if g = 1 then rst X.n ga g a k else 0) =
      rst X.n ga g a k := by fin_cases g <;> simp
  rw [hmon, hmon, ← add_assoc, hmon2]
  have h2 : ∑ b, ∑ i ∈ oddLevels d, (if g = 1 - RF.bg b ∧ a = b + (i : ZMod d) ∧ k = X.n then p.y b i else 0) =
      ∑ i ∈ oddLevels d, if g = RF.bg a ∧ k = X.n then p.y (a - (i : ZMod d)) i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : Odd i := (Finset.mem_filter.1 hi).2
    rw [Finset.sum_eq_single (a - (i : ZMod d))]
    · rw [← bg_add hX.1 _ i hi']; simp
    · intro b _ hb
      rw [if_neg]
      rintro ⟨-, h, -⟩
      exact hb (by rw [h]; simp)
    · simp
  have h1 : ∑ b, ∑ i ∈ oddLevels d, (if g = RF.bg b ∧ a = b ∧ k = X.n then V.l ^ i * p.y b i else 0) =
      ∑ i ∈ oddLevels d, if g = RF.bg a ∧ k = X.n then V.l ^ i * p.y a i else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · simp
  have h3 : ∑ b, (if g = RF.bg b ∧ a = b ∧ k = X.n then p.u b else 0) =
      if g = RF.bg a ∧ k = X.n then p.u a else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · simp
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3]
  by_cases hc : g = RF.bg a ∧ k = X.n
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [rst, and_self, if_true]
    rw [hm a, p.bal a]
    ring
  · simp [rst, hc]
end GlobalTheory.PlanValue
