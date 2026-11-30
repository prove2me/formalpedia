-- Prove2me | solution 1 for GlobalTheory.GoodDepth.ConjPkg.val_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:20.401126+00:00
-- url     : https://prove2.me/submissions/98395c33-8e80-4020-955b-0174c1c20dfe

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
import Theorems.hex_57.hex_46.Thm_GlobalTheory_GoodDepth_ConjPkg_rk_alt
import Theorems.hex_13.hex_8a.Thm_GlobalTheory_GoodDepth_ConjPkg_deg_le
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7b.hex_5e.Thm_GlobalTheory_RowLaw_AddCurve_sum_const
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg
namespace GlobalTheory.GoodDepth.ConjPkg
theorem _root_.solution (hC : RF.CHSupply) (hM : RF.MONSupply) (C1 : ℝ) (P : RF.Par) (l : ℕ) (hP : ParOK P) (hl : 5 ≤ l)
    (Pk : RF.PkgPhiC P l C1) (y u : P.Pl → ℕ) (hW : ∀ z, Pk.W z = (l + 1) * y z + u z)
    (hy : ∀ z, (RF.GlobalTheory.bi 0 0 1 (y z)).Attains (Pk.R.X z) (Pk.R.F z) (RF.blockBd l (P.k - 1) P.m 1 (y z))) :
    Pk.ν ≤ ∑ z, (RF.blockBd l (P.k - 1) P.m 1 (y z) + RF.chBd l (P.k - 1) P.m (u z)) + Pk.rest / ((l : ℝ) - 1) := by
  obtain ⟨R, alt, gaC, W, nW, T, θ0, rest, ν, hsupp, hmain, hrest, hrows, hD, hval⟩ := Pk
  obtain ⟨C, V, hV, I, J, X, F, hX⟩ := R
  dsimp only at *
  subst hV
  have hk : 4 ≤ P.k := by have := hP.mk_le; have := hP.m_pos; omega
  have hl' : (5 : ℝ) ≤ V.l := by exact_mod_cast hl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hrk := fun z => rk_alt (X z) (alt z)
  have hr : P.r = P.k - 1 + P.m := hP.r_eq
  have hm : ∀ z, (X z).j + (X z).j' = P.m := fun z => (hX z).2
  have key := hval (fun z =>
    [(RF.GlobalTheory.bi 0 0 1 (y z), RF.blockBd V.l (P.k - 1) P.m 1 (y z)),
     (RF.GlobalTheory.ch 0 0 (u z), RF.chBd V.l (X z).n (X z).m (u z)),
     (RF.GlobalTheory.mon 0 (expEven (P.k - 1) 0 (gaC z)) P.r,
       (RF.monDegAll (X z) 0 (expEven (P.k - 1) 0 (gaC z)) P.r : ℝ) / ((V.l : ℝ) - 1)),
     (RF.GlobalTheory.mon 0 (expOdd (gaC z)) P.r,
       (RF.monDegAll (X z) 0 (expOdd (gaC z)) P.r : ℝ) / ((V.l : ℝ) - 1))]) ?_ ?_ ?_ ?_
  · refine key.trans ?_
    rw [hrest, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hd := deg_le (X z) (P.k - 1) 0 P.r (gaC z)
    rw [Nat.cast_zero, mul_zero, add_zero] at hd
    have hd' := div_le_div_of_nonneg_right hd (c := (V.l : ℝ) - 1) (by linarith)
    rw [add_div] at hd'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (hX z).1, (hX z).2]
    linarith
  · intro z p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hy z
    · exact (hC C V 2 (I z) (J z) (X z) (F z) 0 0 (hrk z).1 (u z)).1 (alt z)
    · exact (hM C V 2 (I z) (J z) (X z) (F z) 0 _ _).1
    · exact (hM C V 2 (I z) (J z) (X z) (F z) 0 _ _).1
  · intro z p hp g e M he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · cases he
    · cases he
    · cases he
      exact ⟨0, fun a k ha => by simp [expEven, ha]⟩
    · cases he
      exact ⟨1, fun a k ha => by simp [expOdd, ha]⟩
  · refine le_trans ?_ hrows
    have : ∀ z : P.Pl, (X z).n + ((X z).n + (P.r + (P.r + 0))) ≤ 4 * P.r := by
      intro z; rw [(hX z).1]; omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RF.GlobalTheory.what₂]
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun z _ => this z
    rw [Finset.sum_const, Finset.card_univ, hP.card, smul_eq_mul] at h2
    nlinarith
  · intro z s k
    have e0 := (hrk z).2.1
    have e1 := (hrk z).2.2
    have hn := (hX z).1
    have hmz := hm z
    have hs := hsupp z s k
    have hw := hW z
    have hma := hmain z
    have hs2 : s = 0 ∨ s = 1 := (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RF.GlobalTheory.wt, hn]
    rcases hs2 with rfl | rfl
    · have hmin : min P.r ((X z).rkF 0 0) = (X z).rkF 0 0 := min_eq_right (by omega)
      by_cases hkn : k = P.k - 1
      · subst hkn
        have c1 : 1 ≤ P.k - 1 := by omega
        have c2 : P.k - 1 ≤ (X z).rkF 0 0 := by omega
        simp [expEven, expOdd, hmin, c1, c2, hma, hw, h10.symm]
        ring
      · by_cases hg : gaC z 0 k = 0
        · simp [expEven, expOdd, hkn, hg, h10.symm]
        · simp [expEven, expOdd, hkn, hmin, hs hg, h10.symm]
    · have hmin : min P.r ((X z).rkF 0 1) = (X z).rkF 0 1 := min_eq_right (by omega)
      by_cases hg : gaC z 1 k = 0
      · simp [expEven, expOdd, hg, h10, h11, h10.symm]
      · simp [expEven, expOdd, hmin, hs hg, h10, h11, h10.symm]
end GlobalTheory.GoodDepth.ConjPkg
