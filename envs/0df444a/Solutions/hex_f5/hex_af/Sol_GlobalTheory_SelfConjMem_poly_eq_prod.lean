-- Prove2me | solution 1 for GlobalTheory.SelfConjMem.poly_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:18:44.631961+00:00
-- url     : https://prove2.me/submissions/5e721827-fbc8-4433-9954-79aa951c1c2f

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_ed.hex_c4.Thm_GlobalTheory_SelfConjMem_prod_single_pow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SelfConjMem
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)] (X : RowData C V d I J) (F : RF.Flag X)
namespace GlobalTheory.SelfConjMem
theorem _root_.solution (b : RF.GlobalTheory d) (h : ∀ g a k, b.wt X g a k ≠ 0 → 1 ≤ k ∧ k ≤ X.rkF g a) :
    b.poly X F = ∏ g, ∏ a, ∏ k ∈ Finset.range (X.rkF g a),
      MvPolynomial.rename (F.letter g a) (minorK C (b.what₂ X.n) (X.rkF g a) (k + 1)) ^ b.wt X g a (k + 1) := by
  cases b with
  | bi g0 a0 i y =>
    show (MvPolynomial.rename (F.letter g0 a0) (minorK C X.n (X.rkF g0 a0) X.n) ^ (V.l ^ i * y) *
        MvPolynomial.rename (F.letter (1 - g0) (a0 + (i : ZMod d)))
          (minorK C X.n (X.rkF (1 - g0) (a0 + (i : ZMod d))) X.n) ^ y : MvPolynomial (Fin X.n × WV I) C) =
      ∏ g, ∏ a, ∏ k ∈ Finset.range (X.rkF g a),
        MvPolynomial.rename (F.letter g a) (minorK C X.n (X.rkF g a) (k + 1)) ^
          (RF.GlobalTheory.bi g0 a0 i y).wt X g a (k + 1)
    simp only [RF.GlobalTheory.wt, pow_add, Finset.prod_mul_distrib]
    rw [prod_single_pow X.rkF (fun g a k => MvPolynomial.rename (F.letter g a) (minorK C X.n (X.rkF g a) k)),
      prod_single_pow X.rkF (fun g a k => MvPolynomial.rename (F.letter g a) (minorK C X.n (X.rkF g a) k))]
    · intro hy
      apply h
      simp [RF.GlobalTheory.wt, hy]
    · intro hy
      apply h
      simp only [RF.GlobalTheory.wt, and_self, if_true]
      omega
  | ch g0 a0 u =>
    show (MvPolynomial.rename (F.letter g0 a0) (minorK C X.n (X.rkF g0 a0) X.n) ^ u : MvPolynomial (Fin X.n × WV I) C) =
      ∏ g, ∏ a, ∏ k ∈ Finset.range (X.rkF g a),
        MvPolynomial.rename (F.letter g a) (minorK C X.n (X.rkF g a) (k + 1)) ^
          (RF.GlobalTheory.ch g0 a0 u).wt X g a (k + 1)
    simp only [RF.GlobalTheory.wt]
    rw [prod_single_pow X.rkF (fun g a k => MvPolynomial.rename (F.letter g a) (minorK C X.n (X.rkF g a) k))]
    · intro hy
      apply h
      simp [RF.GlobalTheory.wt, hy]
  | mon g0 e N =>
    show (∏ a : ZMod d, MvPolynomial.rename (F.letter g0 a) (monP C N (X.rkF g0 a) (e a)) :
        MvPolynomial (Fin N × WV I) C) =
      ∏ g, ∏ a, ∏ k ∈ Finset.range (X.rkF g a),
        MvPolynomial.rename (F.letter g a) (minorK C N (X.rkF g a) (k + 1)) ^
          (RF.GlobalTheory.mon g0 e N).wt X g a (k + 1)
    simp only [RF.GlobalTheory.wt]
    symm
    rw [Finset.prod_eq_single g0]
    symm
    · refine Finset.prod_congr rfl fun a _ => ?_
      unfold monP
      rw [map_prod]
      simp only [map_pow]
      rw [← Finset.prod_subset (s₁ := Finset.range (min N (X.rkF g0 a))) (Finset.range_subset_range.2 (min_le_right _ _))]
      · rw [Finset.range_eq_Ico, Finset.prod_Ico_add' (fun k => MvPolynomial.rename (F.letter g0 a) (minorK C N (X.rkF g0 a) k) ^ (if True ∧ 1 ≤ k ∧ k ≤ min N (X.rkF g0 a) then e a k else 0)) 0 _ 1]
        rw [show Finset.Ico (0 + 1) (min N (X.rkF g0 a) + 1) = Finset.Icc 1 (min N (X.rkF g0 a)) from by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [if_pos ⟨trivial, Finset.mem_Icc.1 hk⟩]
      · intro k _ hk
        rw [if_neg, pow_zero]
        rw [Finset.mem_range] at hk
        omega
    · intro g _ hg
      simp [hg]
    · simp
end GlobalTheory.SelfConjMem
