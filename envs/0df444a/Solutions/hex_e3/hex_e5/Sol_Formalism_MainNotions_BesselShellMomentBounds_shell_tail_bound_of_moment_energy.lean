-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_tail_bound_of_moment_energy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:33:44.121588+00:00
-- url     : https://prove2.me/submissions/74d9c21e-e0af-439a-962d-b49853a686f9

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_b2.hex_43.Thm_Formalism_MainNotions_BesselShellMomentBounds_majorant_ge_lowest_coordinate_sq
import Theorems.hex_e6.hex_1e.Thm_Formalism_MainNotions_BesselShellMomentBounds_lA_pos
import Theorems.hex_db.hex_08.Thm_Formalism_MainNotions_BesselShellMomentBounds_measurable_lA
import Theorems.hex_67.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_measurableSet_UH
import Theorems.hex_d2.hex_03.Thm_Formalism_MainNotions_BesselShellMomentBounds_quot_conc
import Theorems.hex_16.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_R_le
import Theorems.hex_bd.hex_b4.Thm_Formalism_MainNotions_BesselShellMomentBounds_H_le
import Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes
import Theorems.hex_72.hex_fd.Thm_Formalism_MainNotions_BesselShellMomentBounds_aem_of_meas
import Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_BesselShellMomentBounds_Emom_eq
import Theorems.hex_7c.hex_66.Thm_Formalism_MainNotions_BesselShellMomentBounds_muE_prob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c1.hex_c4.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_corollary_consequence
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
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
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
open Classical
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq C1 CardSubmodulesOfIndexLePow C2 : ℝ) (hCg : 1 ≤ Cg) (hC1 : 1 ≤ C1) (constant_log_relation : 0 ≤ CardSubmodulesOfIndexLePow)
    (hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1 + 4 + |Ch|) ≤ C2) (hSm : ShellSmooth D) (hMe : PhMeas D)
    (ha : ShellMomentBound D Ch Cg Cq C1 CardSubmodulesOfIndexLePow) (hb : ShellEnergyBound D Ch Cg Cq C1) : ShellTailBound D Ch Cg Cq C1 C2 := by
  intro L lam0 ka b bv Bf μG μS νq P w j H q hq1 hq2
  obtain ⟨hLoc, hbv, hShape, hBes, hG, hS, hQ, hnorm, hCay, hw, hw0⟩ := id H
  obtain ⟨hn2, hnbv, hbvb, hka, hkinv, hT⟩ := sizes D Ch Cg hCg L lam0 ka b bv hLoc hbv hShape
  have hconc := quot_conc L.z μG μS νq hG hS hQ
  have hwsm := hSm L P j hCay w hw
  have hPm := aem_of_meas L Bf νq w hconc (hMe L Bf w hBes hwsm)
  have : IsProbabilityMeasure (muE L Bf νq w) := muE_prob L Bf νq w hw0 (hnorm w hwsm)
  have hEq := Emom_eq L Bf νq w hw0 hconc hPm
  set n : ℝ := ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) with hn
  set T : ℝ := Tz D.R.k D.R.rS L.z with hTdef
  have hb2 : 2 ≤ b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hbv0 : 0 ≤ bv := by linarith
  have hn1 : 1 ≤ n := by linarith

  let l' : Fin (D.R.rS + 1) → Mt D.R.k D.R.rS → ℝ := fun a x =>
    if Matrix.of x ∈ UH (Hpk D.R.k D.R.rS) then la D L a (Matrix.of x) else T
  have hl' : ∀ a x, Matrix.of x ∈ UH (Hpk D.R.k D.R.rS) → l' a x = la D L a (Matrix.of x) := by
    intro a x hx; simp only [l', if_pos hx]
  have hl'm : ∀ a, Measurable (l' a) := fun a =>
    Measurable.ite (measurableSet_UH _ _) (measurable_lA L.z a) measurable_const
  have hl'p : ∀ a x, 0 < l' a x := by
    intro a x
    by_cases hx : Matrix.of x ∈ UH (Hpk D.R.k D.R.rS)
    · rw [hl' a x hx]; exact lA_pos L.z L.hz.1 L.hz.2 _ hx a
    · simp only [l', if_neg hx]; linarith

  set H0 : ℝ := H1 D CardSubmodulesOfIndexLePow b ka with hH0
  set R : ℝ := C1 * n ^ 2 * (b + ((j : ℝ) + (((D.R.rS + 1) * q : ℕ) : ℝ))) / ka with hR
  have hK1 : 1 ≤ (1 + 1 / ka) ^ (2 * D.R.rS + 2) := one_le_pow₀ (by have : 0 < 1 / ka := by positivity
                                                                    linarith)
  have hH0one : 1 ≤ H0 := by
    rw [hH0, H1]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hb1 (by positivity)) hK1
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hC1n4 : 1 ≤ C1 * n ^ 4 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hn1)
  have hmq : (((2 * D.R.rS + 2) * q + j : ℕ) : ℝ) ≤ bv := le_trans hq2 (div_le_self hbv0 hC1n4)
  have ht : (j : ℝ) + (((D.R.rS + 1) * q : ℕ) : ℝ) ≤ b := by
    have : j + (D.R.rS + 1) * q ≤ (2 * D.R.rS + 2) * q + j := by nlinarith
    have h' : (j : ℝ) + (((D.R.rS + 1) * q : ℕ) : ℝ) ≤ (((2 * D.R.rS + 2) * q + j : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hRle : R ≤ b ^ (Real.logb 2 C1 + 4 + |Ch|) :=
    R_le b C1 Ch ka n _ hb2 hC1 hn1 (by linarith) hka hkinv (by positivity) ht
  have hE0 : 0 ≤ Real.logb 2 C1 + 4 + |Ch| := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hC1
    positivity
  have hHle : H0 * max 1 R ^ D.R.rS ≤ H1 D C2 b ka := by
    rw [hH0, H1, H1]
    exact H_le b CardSubmodulesOfIndexLePow C2 _ ka R (2 * D.R.rS + 2) D.R.rS (by omega) hb1 hka hE0 hC2 hRle
  have hHpos : 0 < H0 * max 1 R ^ D.R.rS := by positivity

  have hA : ∀ q' ≤ (D.R.rS + 1) * q, ∫⁻ x, ENNReal.ofReal (l' 0 x ^ (2 * q')) ∂(muE L Bf νq w) ≤
      ENNReal.ofReal (H0 ^ (2 * q')) := by
    intro q' hq'
    rw [← hEq (fun g => ENNReal.ofReal (la D L 0 g ^ (2 * q'))) _ ((hl'm 0).pow_const _).ennreal_ofReal
      (fun x hx => by rw [hl' 0 x hx])]
    have hq'2 : 2 * q' ≤ (2 * D.R.rS + 2) * q := by nlinarith
    refine ha L lam0 ka b bv Bf μG μS νq P w j H q' ?_ ?_
    · have : (q' : ℝ) ≤ (((2 * D.R.rS + 2) * q : ℕ) : ℝ) := by
        have : q' ≤ (2 * D.R.rS + 2) * q := by omega
        exact_mod_cast this
      linarith
    · have h1 : (j : ℝ) + 2 * q' ≤ (((2 * D.R.rS + 2) * q + j : ℕ) : ℝ) := by
        have : j + 2 * q' ≤ (2 * D.R.rS + 2) * q + j := by omega
        exact_mod_cast this
      have h2 : bv / (C1 * n ^ 4) ≤ bv / (C1 * n ^ 2) := by
        apply div_le_div_of_nonneg_left hbv0 (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by norm_num)) (by linarith)
      linarith
  have hB : ∀ c : Fin D.R.rS, ∀ q' ≤ (D.R.rS + 1) * q,
      ∫⁻ x, ENNReal.ofReal ((l' c.succ x / l' c.castSucc x) ^ (2 * q')) ∂(muE L Bf νq w) ≤
        ENNReal.ofReal (R ^ (2 * q')) := by
    intro c q' hq'
    rw [← hEq (fun g => ENNReal.ofReal ((la D L c.succ g / la D L c.castSucc g) ^ (2 * q')))
      (fun x => ENNReal.ofReal ((l' c.succ x / l' c.castSucc x) ^ (2 * q')))
      (((hl'm c.succ).div (hl'm c.castSucc)).pow_const _).ennreal_ofReal
      (fun x hx => by rw [hl' _ x hx, hl' _ x hx])]
    refine le_trans (hb L lam0 ka b bv Bf μG μS νq P w j H
      (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hq1) q' c.val c.isLt) ?_
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity)
    rw [hR]
    have : (q' : ℝ) ≤ (((D.R.rS + 1) * q : ℕ) : ℝ) := by exact_mod_cast hq'
    apply div_le_div_of_nonneg_right _ hka.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hC : ∀ x, T ≤ l' (Fin.last D.R.rS) x ^ 2 := by
    intro x
    by_cases hx : Matrix.of x ∈ UH (Hpk D.R.k D.R.rS)
    · rw [hl' _ x hx]; exact majorant_ge_lowest_coordinate_sq D L _ hx
    · simp only [l', if_neg hx]; nlinarith
  have core := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.corollary_consequence (Mt D.R.k D.R.rS) (muE L Bf νq w) D.R.rS q l' H0 R T hl'm hl'p hH0one hR0 hT
    hA hB hC
  have hmono : ENNReal.ofReal ((H0 * max 1 R ^ D.R.rS) ^ (2 * q)) ≤ ENNReal.ofReal (H1 D C2 b ka ^ (2 * q)) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hHpos.le hHle _)
  refine ⟨fun a => ⟨?_, ?_⟩, ?_⟩
  · rw [hEq (fun g => ENNReal.ofReal (la D L a g ^ (2 * q))) _ ((hl'm a).pow_const _).ennreal_ofReal
      (fun x hx => by rw [hl' a x hx])]
    exact le_trans (core.1 a).1 hmono
  · rw [hEq (fun g => ENNReal.ofReal ((la D L a g)⁻¹ ^ (2 * q))) (fun x => ENNReal.ofReal ((l' a x)⁻¹ ^ (2 * q)))
      ((hl'm a).inv.pow_const _).ennreal_ofReal (fun x hx => by rw [hl' a x hx])]
    exact le_trans (core.1 a).2 hmono
  · intro lam' hlam'
    have hSm' : MeasurableSet {x : Mt D.R.k D.R.rS | ∃ a : Fin (D.R.rS + 1),
        lam' * H1 D C2 b ka ≤ max (l' a x) (l' a x)⁻¹} := by
      have : {x : Mt D.R.k D.R.rS | ∃ a : Fin (D.R.rS + 1), lam' * H1 D C2 b ka ≤ max (l' a x) (l' a x)⁻¹} =
          ⋃ a : Fin (D.R.rS + 1), {x | lam' * H1 D C2 b ka ≤ max (l' a x) (l' a x)⁻¹} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iUnion fun a => measurableSet_le measurable_const ((hl'm a).max (hl'm a).inv)
    rw [hEq _ (Set.indicator {x : Mt D.R.k D.R.rS | ∃ a : Fin (D.R.rS + 1),
        lam' * H1 D C2 b ka ≤ max (l' a x) (l' a x)⁻¹} 1) (measurable_one.indicator hSm') (by
      intro x hx
      simp only [Set.indicator, Set.mem_ofPred_eq, hl' _ x hx, Pi.one_apply])]
    rw [lintegral_indicator_one hSm']
    refine le_trans (measure_mono ?_) (le_trans (core.2 lam' hlam') ?_)
    · rintro x ⟨a, hax⟩
      exact ⟨a, le_trans (mul_le_mul_of_nonneg_left hHle hlam'.le) hax⟩
    · apply ENNReal.ofReal_le_ofReal
      have e1 : lam' ^ (-(2 * (q : ℝ))) = (lam' ^ (2 * q))⁻¹ := by
        rw [Real.rpow_neg hlam'.le]
        congr 1
        have : (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      rw [e1, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ D.R.rS := Nat.cast_nonneg _
      linarith
end Formalism.MainNotions.BesselShellMomentBounds
