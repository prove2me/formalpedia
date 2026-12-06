-- Prove2me | solution 1 for GlobalTheory.ThA.BpDict.bpIneq_of_thmBpAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:04:24.931851+00:00
-- url     : https://prove2.me/submissions/818e6feb-c7b5-4ccc-9dc2-432f59c08a9e

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSq
import Definitions.hex_a9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselEnergyNormalisedFrameChangeStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVectorStatement
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_91.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBesselScaleBound
import Theorems.hex_51.hex_48.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_Ew_top
import Theorems.hex_4b.hex_de.Thm_GlobalTheory_T_besselEnergy_normalised_frame_change
import Theorems.hex_50.hex_4b.Thm_GlobalTheory_T_exists_unipotentHaarMeasure_ratio
import Theorems.hex_4d.hex_31.Thm_GlobalTheory_T_orbitalSquare_eq_hilbertSchmidt_normalisedVector
import Theorems.hex_93.hex_c7.Thm_GlobalTheory_ThA_BpDict_card_rootPat_le
import Theorems.hex_1e.hex_f2.Thm_GlobalTheory_ThA_BpDict_conjF_one
import Theorems.hex_fe.hex_2d.Thm_GlobalTheory_ThA_BpDict_const_le
import Theorems.hex_5c.hex_0f.Thm_GlobalTheory_ThA_BpDict_gamLev_one
import Theorems.hex_ad.hex_be.Thm_GlobalTheory_ThA_BpDict_hsNormSq_nonneg
import Theorems.hex_2e.hex_6e.Thm_GlobalTheory_ThA_BpDict_isLocPt_swap
import Theorems.hex_02.hex_c9.Thm_GlobalTheory_ThA_BpDict_orbSq_eq_zero
import Theorems.hex_38.hex_7f.Thm_GlobalTheory_ThA_BpDict_ptG_swap
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_ThA_BpDict_ptWeight_swap
import Theorems.hex_a7.hex_fc.Thm_GlobalTheory_jN2_eq_normSq_base_besselNormSq_eq_bigCellNormSq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.BpDict
theorem solution : ∃ c₃ : ℝ, ∀ (D : D7) (L : LocBessel D.R.k D.R.rS) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (U U' : ℕ → ℝ) (p : KB.Pl ⟨D.R.k, D.R.rS, Tz D.R.k D.R.rS L.z, Tz D.R.k D.R.rS L.z', U, U'⟩ L.Wp L.Wq) (f : B.Mat D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)) (A b C₄ Cb : ℝ) (n₀ p₀ : ℕ), IsStdOf L μsec p.T.base → L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ → c₃ * ((D.R.rS : ℝ) + 1) ^ 2 * ((D.R.rS : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) + 1) ≤ A → B.InCC A 1 f → 3 ≤ b → C₄ + 1 ≤ Cb → ((2 * p₀ + n₀ : ℕ) : ℝ) ≤ Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 → TBB.ThmBpAt p f b C₄ n₀ p₀ → ∀ γ : Point ℂ (D.R.rS + 1), ThB.Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0 → ThB.BpIneq D Cb L f μsec b γ := by
  obtain ⟨c₃, hc₃⟩ := GlobalTheory.T.orbitalSquare_eq_hilbertSchmidt_normalisedVector
  refine ⟨c₃, ?_⟩
  intro D L μsec U U' p f A b C₄ Cb n₀ p₀ hstd hc hκ0 hκt hA hf hb hC hn hBp γ hγ
  unfold ThB.BpIneq
  rcases lt_or_gt_of_ne hγ with hG | hG
  · rw [orbSq_eq_zero L f γ hG, mul_zero]; exact zero_le
  obtain ⟨cN, hcN⟩ := GlobalTheory.T.exists_unipotentHaarMeasure_ratio D.R.k D.R.rS
  have hk : 1 ≤ D.R.k := p.T.base.k_pos
  have hc0 : (cStd : ℂ) ≠ 0 := by unfold cStd; simp
  have hcc : cStd / L.c = 1 := by rw [hc]; exact div_self hc0
  have horb := hc₃ D.R.k D.R.rS L μsec p.T.base cN A p.ν' p.m₀ f hstd hcN hc hκ0 hκt p.hF hA hf γ hG
  have hnorm := GlobalTheory.T.besselEnergy_normalised_frame_change D.R.k D.R.rS L μsec p.T.base cN f hk hstd hcN (hc ▸ hc0) hκ0 hκt
  have hj : ThB.jNorm2 L f μsec = ENNReal.ofReal ((L.κN.toReal * cN) ^ 4) * TBB.jN2 p f := by
    rw [GlobalTheory.jN2_eq_normSq_base.besselNormSq_eq_bigCellNormSq]
    unfold lamN at hnorm
    rw [hcc, conjF_one, norm_one, inv_one, gamLev_one, one_pow, mul_one, div_one] at hnorm
    refine Eq.trans ?_ hnorm
    unfold ThB.jNorm2 jNormSq
    refine lintegral_congr fun q => ?_
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hsNormSq_nonneg _)]
  have hTT : TBB.TTp p = Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z' := by
    unfold TBB.TTp
    rw [hstd.1, hstd.2.1]
  have hGp : TBB.Gp p (γ.1.map fun b => (b.2, b.1)) = ThB.Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ := by
    unfold TBB.Gp
    rw [hTT]
    exact ptG_swap _ _ γ
  have hB := hBp _ (isLocPt_swap γ) (hGp ▸ hG)
  rw [P.TBBx2.Tri.Ew_top p f (isLocPt_swap γ), hGp, hTT] at hB
  rw [horb, hj, ptWeight_swap _ _ hk]
  have hle := const_le D.R.rS (rootPat γ).card (2 * p₀ + n₀) b C₄ Cb _ (card_rootPat_le γ) hb hC hn hG
  unfold KB.Pl.V at hB
  dsimp only at hB
  set n := TBB.nPt D.R.k D.R.rS (Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z') (γ.1.map fun b => (b.2, b.1)) with hn'
  rcases le_total n 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0, zero_mul]; exact zero_le
  rw [Real.mul_self_sqrt h0] at hB
  set v := ‖B.hsVec (Formalism.FourierDecayAlt.D.vecV p.T.base p.ν' p.m₀ f (γ.1.map fun b => (b.2, b.1)))‖ ^ 2 with hv
  set K := (L.κN.toReal * cN) ^ 4 with hK
  set Q := (Real.pi ^ (rootPat γ).card) ^ 2 with hQ
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have e1 : ENNReal.ofReal n * ENNReal.ofReal (K * Q * v) =
      ENNReal.ofReal K * (ENNReal.ofReal Q * ENNReal.ofReal (n * v)) := by
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul hQ0, ← ENNReal.ofReal_mul hK0]
    congr 1; ring
  rw [e1, mul_left_comm _ (ENNReal.ofReal K)]
  refine mul_le_mul_right ?_ _
  refine (mul_le_mul_right hB _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hQ0]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
