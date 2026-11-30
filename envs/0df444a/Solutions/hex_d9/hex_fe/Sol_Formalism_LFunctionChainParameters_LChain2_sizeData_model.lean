-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.sizeData_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:14:09.614774+00:00
-- url     : https://prove2.me/submissions/f920aa74-60ff-4541-aaa4-580e2880471b

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_5b.hex_f2.Thm_Formalism_LFunctionChainParameters_LChain2_phi_card_pos
import Theorems.hex_96.hex_a1.Thm_Formalism_LFunctionChainParameters_LChain2_ranks_of_places
import Theorems.hex_3e.hex_d5.Thm_Formalism_LFunctionChainParameters_LChain2_modLat_cancel
import Theorems.hex_ea.hex_ed.Thm_Formalism_LFunctionChainParameters_LChain2_model_card
import Theorems.hex_1e.hex_2c.Thm_Formalism_LFunctionChainParameters_LChain2_model_lat
import Theorems.hex_b7.hex_f3.Thm_Formalism_LFunctionChainParameters_LChain2_model_place
import Theorems.hex_34.hex_e2.Thm_Formalism_LFunctionChainParameters_LChain2_levelPrime
import Theorems.hex_23.hex_15.Thm_Formalism_LFunctionChainParameters_LChain2_absorb1
import Theorems.hex_d6.hex_f8.Thm_Formalism_LFunctionChainParameters_LChain2_wmean_const
import Theorems.hex_b4.hex_99.Thm_Formalism_LFunctionChainParameters_LChain2_constsExist
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg
import Theorems.hex_41.hex_28.Thm_Formalism_LFunctionChainParameters_UnitWeightPartition_deficit_bounds
import Theorems.hex_ca.hex_2b.Thm_Formalism_RankGapBounds_WeightedMeanData_wmean_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
set_option maxHeartbeats 1000000
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : ArithDataModel := by
  intro K _ _ _ _ v0 H _ _ _ D ell N TT T2 m a w x ε k La v lg cHH eDiv eLoss hx hε hk hLa hv hm hTT hsg20
  have hx0 : 0 < x := by linarith
  have hk0 : 0 < k := by linarith
  have hsg : 0 < x ^ (-cHH) := Real.rpow_pos_of_pos hx0 _
  have hf : 1 ≤ (PhiSet (H := H)).card := phi_card_pos
  have hfr : (1 : ℝ) ≤ ((PhiSet (H := H)).card : ℝ) := by exact_mod_cast hf
  have hb : 0 < bTx x ε := Real.exp_pos _
  have hb2 : 2 ≤ bTx x ε := by
    have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
    have := Real.add_one_le_exp (x ^ ε)
    unfold bTx
    linarith
  obtain ⟨T, hTp, hTn0, hT4, hsmall⟩ := levelPrime (PhiSet (H := H)).card (bTx x ε) hf
    (⌈18 * ((PhiSet (H := H)).card : ℝ) / (x ^ (-cHH)) ^ 2⌉₊ + 3)
  have hT : 4 ≤ T := by omega
  have hTr : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hMw : 1 / x ^ (-cHH) ≤ ((⌈1 / x ^ (-cHH)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hMw2 : ((⌈1 / x ^ (-cHH)⌉₊ : ℕ) : ℝ) < x ^ cHH + 1 := by
    have h1 : 1 / x ^ (-cHH) = x ^ cHH := by
      rw [Real.rpow_neg hx0.le, one_div, inv_inv]
    rw [h1]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le _)
  have hMpos : 0 < ⌈1 / x ^ (-cHH)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hTa : 2 * (((1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) ≤ bTx x ε ^ 2 := by
    have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
    push_cast
    nlinarith
  obtain ⟨ha, hab, hcard⟩ := model_card (PhiSet (H := H)).card T hT
  set Mw : ℕ := ⌈1 / x ^ (-cHH)⌉₊ with hMwdef
  set F : Fam (Fin Mw) m := modelFam K v0 m (PhiSet (H := H)).card T 2 1 Mw
    (muDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card)))
        (fun _ => ((Real.exp (-(dT (PhiSet (H := H)).card T) / 2) : ℝ) : ℂ) • 1) (ProjectiveLineModels.stdLat K _)
      - muMinDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card))) (fun _ => 1) (ProjectiveLineModels.stdLat K _)) with hF
  have hLat : F.LatHyp (x ^ (-cHH)) := model_lat K v0 m _ T 2 1 Mw _ _ hT hsg hsg20 hMw
  have hPl : F.PlaceHyp (PhiSet (H := H)).card (bTx x ε) :=
    model_place K v0 m _ T 2 1 Mw _ _ hm hf hTp Nat.prime_two (by omega) hT4 hsmall hTa
  have hdu : ∀ u, F.du u = (((T - 2) ^ (PhiSet (H := H)).card : ℕ) : ℝ) := by
    intro u
    show ((Fintype.card (Fin ((T - 2) ^ (PhiSet (H := H)).card)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  have hdupos : ∀ u, 0 < F.du u := fun u => by rw [hdu]; exact_mod_cast ha
  have hrk := ranks_of_places (Fin Mw) F _ _ hf (by nlinarith) hdupos hPl
  set G : Glob := ⟨x, ε, k, La, v, lg, 1 / 4, 6 * x ^ (-cHH), 0⟩ with hG
  set Dd := mkData (W := fun _ : H => Fin Mw) G cHH D ell N TT T2 a w (fun _ => F) with hDd
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnT : (0 : ℝ) < Dd.nT := by
    show (0 : ℝ) < ((Fintype.card TT : ℕ) : ℝ)
    rw [Fintype.card_coe]
    exact_mod_cast hTT.card_pos
  have hnH : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have haa : (0 : ℝ) < Dd.a := mul_pos hx0 hb
  have hP1 : 0 < Dd.nT * Dd.a * Dd.La := mul_pos (mul_pos hnT haa) hLa
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hB0 : 0 < Dd.B0 := by
    show 0 < (2 * (Fintype.card H : ℝ)) * m * bTx x ε * x ^ ε
    positivity
  have hNc : 0 ≤ Dd.Nc := by
    show 0 ≤ (T2.card : ℝ) * k * bTx x ε * x ^ ε / ((Fintype.card H : ℝ) * ((Fintype.card H : ℝ) * x ^ (-ε)))
    have := Real.rpow_pos_of_pos hx0 (-ε)
    positivity
  have hL : 0 < Dd.L := by
    show 0 < Real.log (bTx x ε)
    exact Real.log_pos (by linarith)
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  have hN' : ∀ u, F.N' u = ProjectiveLineModels.stdLat K (Fin ((T - 2) ^ (PhiSet (H := H)).card)) :=
    fun u => modLat_cancel K (tau0 K 2 1) (ProjectiveLineModels.stdLat K (Fin ((T - 2) ^ (PhiSet (H := H)).card)))

  have hbp : 0 < bpTx x ε := div_pos (mul_pos hx0 hb) (Real.exp_pos _)
  have hP3 : 0 < (TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε) := by
    have h1 : (0 : ℝ) < (TT.card : ℝ) := by exact_mod_cast hTT.card_pos
    have h2 : 0 < aTx x ε := mul_pos hx0 hb
    positivity
  have hXpp : 0 < XppH H G := by
    show 0 < aTx x ε / (bpTx x ε / (x * (Fintype.card H : ℝ)))
    have h2 : 0 < aTx x ε := mul_pos hx0 hb
    positivity
  have hSz : ∀ (u : Fin Mw), F.lam u ≤ 1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)) * (TT.card : ℝ)
        * (m : ℝ) * (aTx x ε / k + bpTx x ε) ∧
      F.Rd u ≤ (4 + 4 * (1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)))
        + (∑ u, |F.Rd u|) / XppH H G) * XppH H G := by
    intro u
    constructor
    · have e1 : 1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)) * (TT.card : ℝ)
          * (m : ℝ) * (aTx x ε / k + bpTx x ε) = 1 := by
        calc _ = 1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε))
              * ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)) := by ring
          _ = 1 := div_mul_cancel₀ _ hP3.ne'
      rw [e1]
      exact le_refl (1 : ℝ)
    · have e1 := le_trans (le_abs_self _) (absorb1 (fun u => F.Rd u) u)
      have e2 : (∑ u, |F.Rd u|) / XppH H G * XppH H G = ∑ u, |F.Rd u| := div_mul_cancel₀ _ hXpp.ne'
      have e3 : 0 ≤ (4 + 4 * (1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)))) * XppH H G := by
        positivity
      nlinarith
  have hSabs : 0 ≤ (∑ u, |F.Rd u|) / XppH H G :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hXpp.le
  have hcT : 0 ≤ 1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)) := by positivity

  have hsum : ∑ u : Fin Mw, F.du u ≠ 0 := by
    have : 0 < ∑ u : Fin Mw, F.du u :=
      Finset.sum_pos (fun u _ => hdupos u) ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
    exact this.ne'
  have hHH : ∀ u0 : H, Dd.s u0 - muMinDef F.b' F.X' F.cc ≤ x ^ cHH * bTx x ε := by
    intro u0
    have hfun : (fun u : Fin Mw => Dd.muN u0 u - Dd.h u0 u) = fun _ =>
        muDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card)))
          (fun _ => ((Real.exp (-(dT (PhiSet (H := H)).card T) / 2) : ℝ) : ℂ) • 1) (ProjectiveLineModels.stdLat K _)
        - F.h ⟨0, hMpos⟩ := by
      funext u
      exact congrArg (fun L => muDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card)))
          (fun _ => ((Real.exp (-(dT (PhiSet (H := H)).card T) / 2) : ℝ) : ℂ) • 1) L - F.h ⟨0, hMpos⟩) (hN' u)
    have hs : Dd.s u0 = muDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card)))
          (fun _ => ((Real.exp (-(dT (PhiSet (H := H)).card T) / 2) : ℝ) : ℂ) • 1) (ProjectiveLineModels.stdLat K _)
        - F.h ⟨0, hMpos⟩ := by
      unfold Data.s
      rw [hfun]
      exact wmean_const _ _ hsum
    have hh : muDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card)))
          (fun _ => ((Real.exp (-(dT (PhiSet (H := H)).card T) / 2) : ℝ) : ℂ) • 1) (ProjectiveLineModels.stdLat K _)
        - muMinDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card))) (fun _ => 1) (ProjectiveLineModels.stdLat K _)
        ≤ F.h ⟨0, hMpos⟩ := le_max_right _ _
    have hmin : muMinDef F.b' F.X' F.cc
        = muMinDef (Pi.basisFun K (Fin ((T - 2) ^ (PhiSet (H := H)).card))) (fun _ => 1) (ProjectiveLineModels.stdLat K _) := rfl
    have hpos : 0 ≤ x ^ cHH * bTx x ε := mul_nonneg (Real.rpow_nonneg hx0.le _) hb.le
    rw [hs, hmin]
    linarith

  have hdM0 : 0 < F.dM ⟨0, hMpos⟩ := lt_of_lt_of_le (hdupos _) (hrk ⟨0, hMpos⟩).2
  have hde : 1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ ≤ 2 * ((PhiSet (H := H)).card : ℝ) / (T : ℝ) :=
    (UnitWeightPartition.deficit_bounds _ (T : ℝ) _ _ hdM0 (by linarith)
      ((hPl.2.2.2.2.2 ⟨0, hMpos⟩).2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hdel : F.del = 1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ := rfl
  have hdeF : F.deF = 1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ := by
    have h1 : MatrixLatticeEstimates.RsG F.ι = (Mw : ℝ) * F.du ⟨0, hMpos⟩ := by
      show ∑ _u : Fin Mw, F.du ⟨0, hMpos⟩ = _
      simp
    have h2 : MatrixLatticeEstimates.RsG F.ιf = (Mw : ℝ) * F.dM ⟨0, hMpos⟩ := by
      show ∑ _u : Fin Mw, F.dM ⟨0, hMpos⟩ = _
      simp
    have h3 : (Mw : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
    unfold Fam.deF
    rw [h1, h2, mul_div_mul_left _ _ h3]
  have hsmallde : 2 * ((PhiSet (H := H)).card : ℝ) / (T : ℝ) ≤ (x ^ (-cHH) / 3) ^ 2 := by
    have h1 : 18 * ((PhiSet (H := H)).card : ℝ) / (x ^ (-cHH)) ^ 2 ≤ (T : ℝ) := by
      have h2 : (⌈18 * ((PhiSet (H := H)).card : ℝ) / (x ^ (-cHH)) ^ 2⌉₊ : ℝ) ≤ (T : ℝ) := by
        have : ⌈18 * ((PhiSet (H := H)).card : ℝ) / (x ^ (-cHH)) ^ 2⌉₊ ≤ T := by omega
        exact_mod_cast this
      exact le_trans (Nat.le_ceil _) h2
    have hsq : 0 < (x ^ (-cHH)) ^ 2 := by positivity
    rw [div_le_iff₀ hsq] at h1
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hFP : F.del ≤ 1 / 4 ∧ 5 * x ^ (-cHH) + 3 * Real.sqrt F.deF ≤ 6 * x ^ (-cHH) ∧ 2 * F.e0 ≤ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hdel]
      have h1 : 3 / 4 ≤ F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ := by
        rw [le_div_iff₀ hdM0]; exact (hrk ⟨0, hMpos⟩).1
      linarith
    · have h1 : Real.sqrt F.deF ≤ x ^ (-cHH) / 3 := by
        rw [hdeF]
        calc Real.sqrt (1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩) ≤ Real.sqrt ((x ^ (-cHH) / 3) ^ 2) :=
              Real.sqrt_le_sqrt (le_trans hde hsmallde)
          _ = x ^ (-cHH) / 3 := Real.sqrt_sq (by positivity)
      linarith
    · show 2 * (0 : ℝ) ≤ 0
      norm_num
  obtain ⟨cDiv, cE, cCount, cSlope, cLoss, p1, p2, p3, p4, p5, hDIV, hE, hHC, hCnt, hSl, hLoss⟩ :=
    constsExist Dd eDiv eLoss cHH (4 + 4 * (1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)))
        + (∑ u, |F.Rd u|) / XppH H G) hx0 hnT haa hLa hm hB0 hNc hb hL hk
      (fun _ _ => by show (1 : ℝ) ≤ (T : ℝ); linarith) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact ⟨Mw, G, ⟨cDiv, eDiv, cE, 0, cCount, cSlope, _, cLoss, eLoss, cHH⟩,
    1 / ((TT.card : ℝ) * (m : ℝ) * (aTx x ε / k + bpTx x ε)), fun _ => F, hMpos, hMw2, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, ⟨p1, p2, le_rfl, p3, p4, by positivity, p5⟩,
    ⟨fun _ => hLat, fun _ => hPl, ⟨by linarith, by linarith, fun _ u => hSz u⟩, hv, fun _ u => hdupos u,
      by show (0 : ℝ) ≤ 1 / 4; norm_num, hDIV, hE, hHC, hCnt, hSl, hHH, fun _ => hFP⟩, hLoss⟩
end Formalism.LFunctionChainParameters.LChain2
