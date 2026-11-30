-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.edgeStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:25.561559+00:00
-- url     : https://prove2.me/submissions/00472a52-01fc-47dd-a89d-70eec14fef3b

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Definitions.hex_e6.hex_ec.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleZpowMono
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_87.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_InitialLevelMonoWeights
import Theorems.hex_a7.hex_52.Thm_Formalism_MainNotions_Pf14_initial_level_nonneg
import Theorems.hex_da.hex_36.Thm_Formalism_MainNotions_Pf14_initial_level_mono_weights
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f2.hex_d6.Thm_Formalism_MainNotions_Pf14_basis_fin
import Theorems.hex_fa.hex_7f.Thm_Formalism_MainNotions_Pf14_edgeFamOf
import Theorems.hex_cc.hex_18.Thm_Formalism_MainNotions_Pf14_edgePlane
import Theorems.hex_b6.hex_58.Thm_Formalism_MainNotions_Pf14_flW_dom
import Theorems.hex_95.hex_e3.Thm_Formalism_MainNotions_Pf14_flatSrc
import Theorems.hex_87.hex_cc.Thm_Formalism_MainNotions_Pf14_frames_of
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_26.hex_b7.Thm_Formalism_MainNotions_Pf14_lambda_zero_eq_product
import Theorems.hex_7e.hex_d4.Thm_Formalism_MainNotions_Pf14_level_lower_bound_terms
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_84.hex_00.Thm_Formalism_MainNotions_Pf14_norm_index_count_bound
import Theorems.hex_81.hex_12.Thm_Formalism_MainNotions_Pf14_num
import Theorems.hex_de.hex_3e.Thm_Formalism_MainNotions_Pf14_rank_mul_conductor_div_le_one
import Theorems.hex_c9.hex_08.Thm_Formalism_MainNotions_Pf14_restW_dom
import Theorems.hex_fb.hex_9c.Thm_Formalism_MainNotions_Pf14_scale_neg_mono
import Theorems.hex_10.hex_84.Thm_Formalism_MainNotions_Pf14_scale_pos_le
import Theorems.hex_7f.hex_c8.Thm_Formalism_MainNotions_Pf14_symbol_space_at
import Theorems.hex_b5.hex_6f.Thm_Formalism_MainNotions_Pf14_w_ne_zero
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
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hA : tableLineDegreeFive.admitted D CLa Ck Crk Cdeg)
    (Ct0 CD1 C₂ C₃ : ℝ) (h0 : 0 < Ct0) (h1 : 0 < CD1)
    (hL3 : ∀ C : ℝ, C₂ ≤ C → SymbolRealisableBound C CLa) (hCl : ∀ C : ℝ, C₃ ≤ C → CloudStep C Ct0 CD1 CLa) :
    ∃ Ct0' CD1' Cr C₁ : ℝ, 0 < Ct0' ∧ 0 < CD1' ∧ 0 < Cr ∧ 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → EdgeStep C Ct0' CD1' Cr := by
  have hInc : DualHeightInclusion := hA.2.2.1
  have hBP : BePerfect := hA.2.2.2.1
  have h26 : Formalism.MainNotions.SelectionLemmas.Conclusion2 D CLa Ck Crk Cdeg := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWI : WittIdent := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM : tableLineDegreeFive.LevelPrimesProviso D := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Cg, hCg1, hg2⟩ := symbol_space_at D CLa Ck Crk Cdeg h26
  refine ⟨max Ct0 |Cdeg|, CD1, max Crk 1, max Cg (max C₂ (max C₃ (max 2 (max |CLa| CD1)))),
    lt_of_lt_of_le h0 (le_max_left _ _), h1, lt_of_lt_of_le one_pos (le_max_right _ _),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro C hC
  have c1 : Cg ≤ C := le_trans (le_max_left _ _) hC
  have hC' := le_trans (le_max_right _ _) hC
  have c2 : C₂ ≤ C := le_trans (le_max_left _ _) hC'
  have hC'' := le_trans (le_max_right _ _) hC'
  have c3 : C₃ ≤ C := le_trans (le_max_left _ _) hC''
  have hC3 := le_trans (le_max_right _ _) hC''
  have c4 : 2 ≤ C := le_trans (le_max_left _ _) hC3
  have hC4 := le_trans (le_max_right _ _) hC3
  have c5 : |CLa| ≤ C := le_trans (le_max_left _ _) hC4
  have c6 : CD1 ≤ C := le_trans (le_max_right _ _) hC4
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H e he htgt
  have : Fact p.Prime := ⟨hSet.1.prime⟩
  have : NeZero n' := ⟨by have := hSet.1.two_le; omega⟩
  have hB := hyps_basic (C := C) (by linarith) H
  have hr2 : 2 ≤ r := H.2.1
  have hkr : orbitWindowCount r de h x + 2 * r ≤ (m + 1) - r := H.2.2.2.2.2.2.2.1
  have hcS : 8 * (Dp + 1) ≤ cStar := H.2.2.2.2.2.2.2.2.2.2.1
  have hdom : IsDominant lam0 := H.2.2.2.2.1.2.1
  obtain ⟨K, hk⟩ : ∃ K, m + 1 = r + K := ⟨m + 1 - r, by omega⟩
  have : NeZero r := ⟨by omega⟩
  have : NeZero K := ⟨by omega⟩
  have hrk : r ≤ m + 1 := by omega
  have hw := w_ne_zero hSet.1
  have ha1 : (1 : ℝ) ≤ a := by linarith [hB.two_le_a]
  obtain ⟨φ, hφ⟩ := hWI p n' W Qq O Kf ι σ j w hSet.1
  obtain ⟨F, hF⟩ := frames_of TT r L₁ L₂ de h x hSet.1.even hr2 hB.one_le_depth_alt H.2.2.1
  have hTT := hF.1
  subst hTT
  let _ : Algebra (WF p n') O := algOfIdent j φ
  obtain ⟨E', hE', hL⟩ := hL3 C c2 p W Qq O Kf ι σ j w n' m r F.TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H
    φ hφ K hk hrk F hF
  have hG2 := hg2 C c1 p W Qq O Kf ι σ j w n' m r F.TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H K hk F hF E'
    (fun t ht => (hE' t ht).1)
  obtain ⟨⟨Sg, hle, hcompl, ⟨ιb, b, hb⟩, hrank, _⟩, hdeg⟩ := hG2
  obtain ⟨B, hBgen, hBli, hBc⟩ := basis_fin Sg b hcompl
    (fun P => P ∈ Gen O p K F
      (symbolSpaces CLa p n' O r K F (flatDeg lam0) L₁ (min (orbitWindowCount r de h x) (2 * F.TT.card))
        (mStar p F (r + K) (orbitWindowCount r de h x) (p ^ goodG' r de h x) (cPrime n' r F.TT.card c0 cpp cStar)) a Y)
      (G2d F (flatDeg lam0) E')) hb
  obtain ⟨hm, hhm, hsrc⟩ := he.1
  obtain ⟨hE1, _, _⟩ := edgePlane p n' W Qq O Kf ι σ j w hSet.1 φ hφ m r hm hhm
  obtain ⟨g, hg, hbasis⟩ := hE1 e he hsrc
  set X : ℝ := Cdeg * (F.TT.card : ℝ) *
    (CLa * ((min (orbitWindowCount r de h x) (2 * F.TT.card) : ℕ) : ℝ) ^ 2 * Real.log a * a / ((p : ℝ) * ((r + K : ℕ) : ℝ)) +
      a * (p : ℝ) ^ (-(L₁ : ℤ)) + ((r + K : ℕ) : ℝ) * (p : ℝ) ^ goodG' r de h x) with hX
  have hT : ∀ i, ∀ mm ∈ (B i).support, vsDeg mm ≤ ⌊X⌋₊ := fun i mm hmm =>
    Nat.le_floor (hdeg (B i) (Submodule.subset_span (hBgen i)) mm hmm)
  choose Fs hFs1 hFs2 using fun i => hL g hg (B i) (hBgen i) ⌊X⌋₊ (hT i)
  obtain ⟨Θ, hΘ, n2, oS, tT, D1, sh, hoS, htT, hD1, hsh, hcount, htests⟩ :=
    hCl C c3 p W Qq O Kf ι σ j w n' m r F.TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H φ hφ K hk hrk F hF E' hE'
      _ B hBgen hBli hBc e he htgt hm g hhm hg hbasis (fun i => ∑ o ∈ Finset.range (⌊X⌋₊ + 1), Fs i o)
      (by
        intro i
        rw [← hFs2 i, Submodule.coe_sum, map_sum])
  choose Fv hv1 hv2 hv3 using fun (i : Fin (Module.finrank O Sg)) (o : ℕ) =>
    flatSrc edgePlane p n' W Qq O Kf ι σ j w hSet.1 φ hφ m r (dT F.TT lam0) hm hhm Θ hΘ g hg e hbasis
      (cPrime n' r F.TT.card c0 cpp cStar) o _ (Fs i o) (hFs1 i o).1 rfl (hFs1 i o).2.2
  obtain ⟨_, _, hn3, _⟩ := num C 1 CD1 1 one_pos h1 one_pos c4 (by linarith) c6 (by linarith) p n' m r F.TT L₁ L₂ de h x
    lam0 aT bT a Y cpp c0 Dp cStar H
  have hD1' : D1 ≤ Dp := by
    have : (D1 : ℝ) ≤ Dp := le_trans hD1 hn3
    exact_mod_cast this
  have hoS' : oS ≤ r * F.TT.card * c0 + 2 * r * n' * cpp := by
    have : (oS : ℝ) ≤ ((r * F.TT.card * c0 + 2 * r * n' * cpp : ℕ) : ℝ) := by
      refine le_trans hoS ?_
      unfold om
      push_cast
      exact le_refl _
    exact_mod_cast this
  have hfam := edgeFamOf D hM hBP hInc p n' W Qq O Kf ι σ j w hSet.1 m r (flW (dT F.TT lam0)) (restW F.TT lam0) lam0
    (lambda_zero_eq_product F.TT lam0) (flW_dom _) (restW_dom (by have := hB.m_ge; omega) F.TT lam0 hdom) e he
    (Module.finrank O Sg) n2 ⌊X⌋₊ oS tT D1 cStar (cPrime n' r F.TT.card c0 cpp cStar)
    (by unfold cPrime; omega) (by unfold cPrime; omega)
    (fun i => ∑ o ∈ Finset.range (⌊X⌋₊ + 1), Fv i o)
    (fun i => Θ (∑ o ∈ Finset.range (⌊X⌋₊ + 1), Fs i o)) sh
    (by
      intro i
      refine Submodule.sum_mem _ fun o ho => ?_
      rw [hsrc]
      exact scale_neg_mono w hw (Nat.lt_succ_iff.1 (Finset.mem_range.1 ho)) _ (hv1 i o))
    (by
      intro i
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun o _ => hv2 i o)
    (by
      intro i e' he' hs' hne
      exact Submodule.sum_mem _ fun o _ => hv3 i o e' he' (hs'.trans hsrc) hne)
    (by
      intro i
      rw [map_sum]
      refine Submodule.sum_mem _ fun o _ => ?_
      exact scale_pos_le w 0 _ ((hΘ.2 g hg e hbasis (Fs i o) 0).1 (hFs1 i o).2.1))
    hsh
    (fun c hc => htests _ (fun _ _ => rfl) c hc)
  have hkR : ((r + K : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hk]
  have hXle : X ≤ t0 C (max Ct0 |Cdeg|) p F.TT.card (orbitWindowCount r de h x) L₁ (goodG' r de h x) (m + 1) a := by
    rw [hX, hkR]
    exact level_lower_bound_terms Cdeg CLa C (max Ct0 |Cdeg|) (le_max_right _ _) c5
      p F.TT.card (orbitWindowCount r de h x) (min (orbitWindowCount r de h x) (2 * F.TT.card)) L₁ (goodG' r de h x) (m + 1)
      (min_le_left _ _) (by have := H.1; omega) (by omega) a ha1
  have ht0 := initial_level_nonneg (C := C) (Ct0 := max Ct0 |Cdeg|) (by linarith) (le_trans h0.le (le_max_left _ _)) p F.TT.card
    (orbitWindowCount r de h x) L₁ (goodG' r de h x) (m + 1) ha1
  have hTle : ((⌊X⌋₊ : ℕ) : ℝ) ≤ t0 C (max Ct0 |Cdeg|) p F.TT.card (orbitWindowCount r de h x) L₁ (goodG' r de h x) (m + 1) a := by
    rcases le_or_gt 0 X with hx0 | hx0
    · exact le_trans (Nat.floor_le hx0) hXle
    · rw [Nat.floor_of_nonpos hx0.le]
      simpa using ht0
  refine ⟨Module.finrank O Sg * n2, ⌊X⌋₊ + oS, tT, D1, ?_, ?_, hD1, ?_, hfam⟩
  · push_cast
    linarith
  · have := initial_level_mono_weights (C := C) (by linarith) (le_max_left Ct0 |Cdeg|) p F.TT.card (orbitWindowCount r de h x) L₁ (goodG' r de h x)
      (m + 1) ha1
    linarith
  · have hK : m + 1 - r = K := by omega
    have hp0 : (0 : ℝ) < p := by
      have : 0 < p := by have := H.1; omega
      exact_mod_cast this
    have hY : 0 < Y := by linarith [hB.two_le_Y]
    have hu : 0 ≤ (1 - ((m + 1 : ℕ) : ℝ) * c0 / a) ^ F.TT.card :=
      pow_nonneg (by linarith [rank_mul_conductor_div_le_one c4 H]) _
    have hPi : ∏ t ∈ F.TT, ((Nat.choose (flatDeg lam0 t + (r + K) - 1) (r + K - 1) : ℕ) : ℝ) =
        ∏ t ∈ F.TT, ((Nat.choose (flatDeg lam0 t + (m + 1) - 1) (m + 1 - 1) : ℕ) : ℝ) := by rw [hk]
    have hq : ((p : ℝ) ^ n') ^ (-((r * K : ℕ) : ℤ)) = ((p : ℝ) ^ (n' * (r * (m + 1 - r))))⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← pow_mul, hK]
    rw [hq, hPi, hkR] at hrank
    have := norm_index_count_bound Crk (max Crk 1) ((F.TT.card : ℝ) * (r : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) / Y)
      ((1 - ((m + 1 : ℕ) : ℝ) * c0 / a) ^ F.TT.card) (dimV Kf lam0 : ℝ)
      (∏ t ∈ F.TT, ((Nat.choose (flatDeg lam0 t + (m + 1) - 1) (m + 1 - 1) : ℕ) : ℝ))
      ((p : ℝ) ^ (n' * (r * (m + 1 - r)))) (Module.finrank O Sg) n2 (le_max_left _ _)
      (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)) hY.le) hu
      (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (pow_pos hp0 _)
      (by
        refine le_trans (le_of_eq ?_) hrank
        ring)
      hcount
    refine le_trans (le_of_eq ?_) this
    ring
end Formalism.MainNotions.Pf14
