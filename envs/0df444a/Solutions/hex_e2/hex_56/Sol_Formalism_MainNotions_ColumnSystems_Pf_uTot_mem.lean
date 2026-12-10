-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.uTot_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T00:59:32.400491+00:00
-- url     : https://prove2.me/submissions/444bb934-354b-4863-b156-c226449372b6

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
import Theorems.hex_84.hex_2f.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairProd_pol
import Theorems.hex_4d.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairU_int
import Theorems.hex_73.hex_25.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_pow__27fb2a915458
import Theorems.hex_b2.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_zsmul_mem_sub
import Theorems.hex_16.hex_87.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_mul__3be4286d3b10
import Theorems.hex_bb.hex_11.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_prod__a316e0e2357c
import Theorems.hex_41.hex_09.Thm_Formalism_MainNotions_ColumnSystems_Pf_xi_mono_mem
import Theorems.hex_02.hex_8c.Thm_Formalism_MainNotions_ColumnSystems_Pf_EhS_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_71.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cthL_apply
import Theorems.hex_d0.hex_16.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_at
import Theorems.hex_e0.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_lev_deg
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_d8.hex_fc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_mul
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {O : Type} [CommRing O] [IsDomain O] {s r : ℕ} [NeZero r]
variable (O) (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (mu : ℝ) (b' : SegBlock s r)
variable {O p S aTop aPlus mu b'}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {ju : Fin S.t → ℕ} {jp : ℕ} {G : MvPolynomial (Fin (2 * s + 1) × Fin r) (KK O)} {zU sU : Fin S.t → ℕ}
    {xf : ℕ} {γ : Fin r → ℕ} (hs : ∀ l, sU l ≤ zU l)
    (hz : ∀ l, coarseA p S b' (uTop S l) - b'.o (uTop S l) = zU l - sU l) (hx : aPlus - b'.oPlus = xf)
    (dG : Fin (2 * s + 1) → ℕ) (hGI : G ∈ IntPol O (Fin (2 * s + 1) × Fin r)) (hGP : G ∈ Pol (KK O) r dG)
    (hdeg : ∀ a : Fin (2 * s + 1), (segChain p S aTop b').deg a =
      dG a + jE S (fun l => ju l + sU l) (a.val / 2) + if a.val = 2 * s then jp else 0)
    (hB : S.bPlus = jp + ∑ c, γ c)
    (hY : ∀ m : Fin S.t → ℕ, (∀ l, m l ≤ sU l) → ∀ k,
      G * ∏ l, pairU (KK O) r S l ^ (sU l - m l) ∈
        YCond (KK O) (r := r) ((blockData p S aTop aPlus mu b').lettersAt (fun l => ju l + m l) jp)
          ((blockData p S aTop aPlus mu b').T.J k) ((blockData p S aTop aPlus mu b').T.thr k)) :
    uTot O r S ju jp G zU sU xf γ ∈ (blockData p S aTop aPlus mu b').SSZ O (r := r) := by
  classical
  set E : Fin S.t → MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) :=
    fun l => EhS O r S l with hE
  set R : Fin S.t → MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) :=
    fun l => rename (chainEmb (2 * s + 1) r S.t) (pairU (KK O) r S l) with hR
  set Zv : Fin S.t → MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) :=
    fun l => X (scalZ (2 * s + 1) r S.t (Fin.castSucc l)) with hZv
  set Sv : Fin S.t → MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) :=
    fun l => X (scalS (2 * s + 1) r S.t (Fin.castSucc l)) with hSv
  have hZS : ∀ l, Zv l ^ zU l * Sv l ^ sU l = Zv l ^ (zU l - sU l) *
      ∑ m ∈ Finset.range (sU l + 1), E l ^ m * (-R l) ^ (sU l - m) * ((sU l).choose m : MvPolynomial _ (KK O)) := by
    intro l
    rw [← add_pow]
    have e1 : E l + -R l = Zv l * Sv l := by
      simp only [hE, hR, hZv, hSv]
      rw [EhS_eq]
      ring
    rw [e1, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hs l)]
  have hexp : ∏ l, (Zv l ^ zU l * Sv l ^ sU l) = (∏ l, Zv l ^ (zU l - sU l)) *
      ∑ m ∈ Fintype.piFinset (fun l => Finset.range (sU l + 1)),
        ∏ l, (E l ^ m l * (-R l) ^ (sU l - m l) * ((sU l).choose (m l) : MvPolynomial _ (KK O))) := by
    rw [Finset.prod_congr rfl fun l _ => hZS l, Finset.prod_mul_distrib, Finset.prod_univ_sum]
  unfold uTot
  rw [hexp]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hm' : ∀ l, m l ≤ sU l := fun l =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm l))
  set cf : ℤ := ∏ l, ((-1) ^ (sU l - m l) * ((sU l).choose (m l) : ℤ)) with hcf
  set y := G * ∏ l, pairU (KK O) r S l ^ (sU l - m l) with hy
  have eterm : (∏ l, E l ^ ju l) * EpS O r S ^ jp *
        rename (chainEmb (2 * s + 1) r S.t) G * ((∏ l, Zv l ^ (zU l - sU l)) *
          ∏ l, (E l ^ m l * (-R l) ^ (sU l - m l) * ((sU l).choose (m l) : MvPolynomial _ (KK O)))) *
        X (scalZ (2 * s + 1) r S.t (Fin.last S.t)) ^ xf * ∏ c, X (xiVar (2 * s + 1) r S.t c) ^ γ c =
      cf • ((∏ l, E l ^ (ju l + m l)) * EpS O r S ^ jp *
        (∏ l, Zv l ^ (zU l - sU l)) * X (scalZ (2 * s + 1) r S.t (Fin.last S.t)) ^ xf *
        rename (chainEmb (2 * s + 1) r S.t) y * ∏ c, X (xiVar (2 * s + 1) r S.t c) ^ γ c) := by
    rw [zsmul_eq_mul, hcf, hy]
    simp only [pow_add, Finset.prod_mul_distrib, map_mul, map_prod, map_pow, Int.cast_prod, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have e2 : ∏ l, (-R l) ^ (sU l - m l) = (∏ l, (-1 : MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)) ^ (sU l - m l)) *
        ∏ l, R l ^ (sU l - m l) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => neg_pow _ _
    rw [e2]
    ring
  rw [eterm]
  refine zsmul_mem_sub _ (Submodule.subset_span ?_) cf
  refine Set.mem_iUnion.2 ⟨fun l => ju l + m l, Set.mem_iUnion.2 ⟨jp, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩⟩
  ·
    have hLv : ∀ l : Fin S.t,
        ju l + m l ≤ (segChain p S aTop b').deg ((blockData p S aTop aPlus mu b').letterAt (2 * (uTop S l : ℕ))) ∧
        ju l + m l ≤ (segChain p S aTop b').deg ((blockData p S aTop aPlus mu b').letterAt (2 * (uTop S l : ℕ) + 1)) := by
      intro l
      have hl : l.val < s - S.sigma := l.2
      have a1 : (blockData p S aTop aPlus mu b').letterAt (2 * (uTop S l : ℕ)) = chW (uTop S l) := by
        apply Fin.ext
        show min (2 * (S.sigma + l.val)) (2 * s + 1 - 1) = 2 * (S.sigma + l.val)
        omega
      have a2 : (blockData p S aTop aPlus mu b').letterAt (2 * (uTop S l : ℕ) + 1) = chE (uTop S l) := by
        apply Fin.ext
        show min (2 * (S.sigma + l.val) + 1) (2 * s + 1 - 1) = 2 * (S.sigma + l.val) + 1
        omega
      rw [a1, a2]
      have d1 := hdeg (chW (uTop S l))
      have d2 := hdeg (chE (uTop S l))
      have q1 : (chW (uTop S l)).val / 2 = S.sigma + l.val := by
        show 2 * (S.sigma + l.val) / 2 = _
        omega
      have q2 : (chE (uTop S l)).val / 2 = S.sigma + l.val := by
        show (2 * (S.sigma + l.val) + 1) / 2 = _
        omega
      rw [q1, jE_at] at d1
      rw [q2, jE_at] at d2
      have := hm' l
      constructor <;> omega
    refine ⟨fun l => hLv l, ?_⟩
    have d1 := hdeg (chU s)
    rw [if_pos (show (chU s).val = 2 * s from rfl)] at d1
    show jp ≤ min ((segChain p S aTop b').deg (chU s)) S.bPlus
    exact le_min (by omega) (by omega)
  · refine ⟨y, ⟨⟨?_, ?_⟩, ?_⟩, ∏ c, X (xiVar (2 * s + 1) r S.t c) ^ γ c, ?_, ?_⟩
    ·
      have h1 := hom_Pol_mul (KK O) hGP (pairProd_pol (r := r) (KK O) S (fun l => sU l - m l))
      have hd : ((blockData p S aTop aPlus mu b').lettersAt (fun l => ju l + m l) jp).deg =
          dG + fun a : Fin (2 * s + 1) => jE S (fun l => sU l - m l) (a.val / 2) := by
        funext a
        refine (lev_deg p S aTop aPlus mu b' (fun l => ju l + m l) jp a).trans ?_
        rw [hdeg a]
        simp only [Pi.add_apply]
        have hj : jE S (fun l => ju l + sU l) (a.val / 2) =
            jE S (fun l => ju l + m l) (a.val / 2) + jE S (fun l => sU l - m l) (a.val / 2) := by
          unfold jE
          split_ifs with h
          · have := hm' ⟨a.val / 2 - S.sigma, by unfold SegData.t; omega⟩
            dsimp only
            omega
          · rfl
        omega
      show y ∈ Pol (KK O) r ((blockData p S aTop aPlus mu b').lettersAt (fun l => ju l + m l) jp).deg
      rw [hd]
      exact h1
    · exact (Submodule.mem_iInf _).2 fun k => hY m hm' k
    · exact intPol_mul' hGI (intPol_prod' _ _ fun l _ => intPol_pow' (pairU_int S l) _)
    · show _ ∈ XiPolZ O (2 * s + 1) r S.t (S.bPlus - jp)
      exact xi_mono_mem _ _ _ γ (by omega)
    · have hfin : (∏ l, E l ^ (ju l + m l)) * EpS O r S ^ jp *
          (∏ l, Zv l ^ (zU l - sU l)) * X (scalZ (2 * s + 1) r S.t (Fin.last S.t)) ^ xf *
          rename (chainEmb (2 * s + 1) r S.t) y * ∏ c, X (xiVar (2 * s + 1) r S.t c) ^ γ c =
        (∏ l, E l ^ (ju l + m l)) * EpS O r S ^ jp *
          (∏ l : Fin S.t, Zv l ^ (coarseA p S b' (uTop S l) - b'.o (uTop S l))) *
          X (scalZ (2 * s + 1) r S.t (Fin.last S.t)) ^ (aPlus - b'.oPlus) *
          rename (chainEmb (2 * s + 1) r S.t) y * ∏ c, X (xiVar (2 * s + 1) r S.t c) ^ γ c := by
        simp only [hz, hx]
      exact hfin
end Formalism.MainNotions.ColumnSystems.Pf
