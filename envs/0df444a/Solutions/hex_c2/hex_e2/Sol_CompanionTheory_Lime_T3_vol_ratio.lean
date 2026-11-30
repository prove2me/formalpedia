-- Prove2me | solution 1 for CompanionTheory.Lime.T3.vol_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:13:32.766048+00:00
-- url     : https://prove2.me/submissions/d839e9da-6b0c-41a5-885f-409be3d5e5a5

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
import Theorems.hex_76.hex_54.Thm_CompanionTheory_Lime_T3_hs_box
import Theorems.hex_fd.hex_ae.Thm_CompanionTheory_Lime_T3_near_one
import Theorems.hex_0a.hex_59.Thm_CompanionTheory_Lime_T3_entry_le
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_d0.hex_2b.Thm_Formalism_REAL_continuous_hs_real_place_taylor
import Theorems.hex_02.hex_d8.Thm_Formalism_REAL_det_leftMulReal_eq_one
import Theorems.hex_69.hex_ae.Thm_Formalism_REAL_determinant_character_mul
import Theorems.hex_de.hex_60.Thm_Formalism_REAL_determinant_character_mul_inv
import Theorems.hex_99.hex_f1.Thm_Formalism_REAL_of_leftMulReal_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
namespace CompanionTheory.Lime.T3
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) (μ : Measure (UJ ε)) [SFinite μ] [μ.IsMulLeftInvariant]
    {δ R : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hR0 : 0 ≤ R) :
    μ {g | hsG g ≤ R ^ 2} ≤ ENNReal.ofReal ((4 * n * (Real.sqrt n + 1) * R / δ) ^ (2 * n ^ 2)) * μ (nearSet ε δ) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let lam : Measure (MatrixCoordinates n) := Measure.addHaar
  set s : ℝ := δ / (4 * n) with hs_def
  have hs0 : 0 < s := by positivity
  have hns : n * s = δ / 4 := by rw [hs_def]; field_simp
  let O : Set (MatrixCoordinates n) := closedBall (Matrix.of.symm 1) s
  have hO : ∀ x ∈ O, hs (Matrix.of x - 1) ≤ (δ / 4) ^ 2 := by
    intro x hx
    rw [← hns]
    refine hs_box fun i j => ?_
    set o : MatrixCoordinates n := Matrix.of.symm 1 with ho
    have h1 : ‖x - o‖ ≤ s := by rwa [← mem_closedBall_iff_norm]
    exact ((norm_le_pi_norm ((x - o) i) j).trans (norm_le_pi_norm (x - o) i)).trans h1
  have hof : Continuous (fun x : MatrixCoordinates n => Matrix.of x) := continuous_id
  have hofs : Continuous (fun x : Matrix (Fin n) (Fin n) ℂ => (Matrix.of.symm x : MatrixCoordinates n)) := continuous_id
  have hfr : Module.finrank ℝ (MatrixCoordinates n) = 2 * n ^ 2 := by
    simp [MatrixCoordinates, Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring
  have hB_pos : 0 < lam (ball 0 1) := measure_ball_pos lam _ one_pos
  have hB_fin : lam (ball 0 1) < ⊤ := measure_ball_lt_top
  have hOv : lam O = ENNReal.ofReal (s ^ (2 * n ^ 2)) * lam (ball 0 1) := by
    rw [Measure.addHaar_closedBall lam _ hs0.le, hfr]
  set W := nearSet ε δ
  set ρ : ℝ := R * (Real.sqrt n + 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set S : Set (UJ ε) := {g | hsG g ≤ R ^ 2} with hS
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_hs_real_place_taylor.comp (continuous_coeMatrix ε)) continuous_const).measurableSet
  let Φ : UJ ε × MatrixCoordinates n → MatrixCoordinates n := fun p => leftMulReal (coeMatrixAlt ε p.1⁻¹) p.2
  have hΦ : Continuous Φ := by
    show Continuous fun p : UJ ε × MatrixCoordinates n =>
      (Matrix.of.symm (coeMatrixAlt ε p.1⁻¹ * Matrix.of p.2) : MatrixCoordinates n)
    exact hofs.comp (((continuous_coeMatrix ε).comp (continuous_inv.comp continuous_fst)).matrix_mul
      (hof.comp continuous_snd))
  let T : Set (UJ ε × MatrixCoordinates n) := {p | hsG p.1 ≤ R ^ 2} ∩ Φ ⁻¹' O
  have hT : MeasurableSet T :=
    (isClosed_le ((continuous_hs_real_place_taylor.comp (continuous_coeMatrix ε)).comp continuous_fst)
      continuous_const).measurableSet.inter (isClosed_closedBall.preimage hΦ).measurableSet
  have h1 : (μ.prod lam) T = μ S * lam O := by
    rw [Measure.prod_apply hT]
    have : ∀ g, lam (Prod.mk g ⁻¹' T) = S.indicator (fun _ => lam O) g := by
      intro g
      by_cases hg : g ∈ S
      · rw [Set.indicator_of_mem hg]
        have hdet : LinearMap.det (leftMulReal (coeMatrixAlt ε g⁻¹)) = 1 := det_leftMulReal_eq_one (g⁻¹).2
        have e : Prod.mk g ⁻¹' T = leftMulReal (coeMatrixAlt ε g⁻¹) ⁻¹' O := by
          ext x
          simp only [T, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Φ]
          exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
        rw [e, Measure.addHaar_preimage_linearMap lam (by rw [hdet]; exact one_ne_zero), hdet]
        simp
      · rw [Set.indicator_of_notMem hg]
        have e : Prod.mk g ⁻¹' T = ∅ := by
          ext x
          simp only [T, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h => absurd h hg
        rw [e, measure_empty]
    simp_rw [this]
    rw [lintegral_indicator_const hS_meas, mul_comm]
  have hq : (δ / 4) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (μ.prod lam) T ≤ μ W * lam (closedBall 0 ρ) := by
    rw [Measure.prod_apply_symm hT]
    calc ∫⁻ x, μ ((fun g => (g, x)) ⁻¹' T) ∂lam
        ≤ ∫⁻ x, (closedBall (0 : MatrixCoordinates n) ρ).indicator (fun _ => μ W) x ∂lam := by
          refine lintegral_mono fun x => ?_
          by_cases hne : ((fun g => (g, x)) ⁻¹' T).Nonempty
          · obtain ⟨h, hh⟩ := hne
            have hh1 : hsG h ≤ R ^ 2 := hh.1
            have hh2 := hO _ hh.2
            simp only [Φ] at hh2
            rw [of_leftMulReal_apply] at hh2
            have hx : x ∈ closedBall (0 : MatrixCoordinates n) ρ := by
              rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ0]
              intro i
              rw [pi_norm_le_iff_of_nonneg hρ0]
              intro j
              have := entry_le (g := coeMatrixAlt ε h) hR0 hh1 (hh2.trans hq) i j
              rw [← Matrix.mul_assoc, determinant_character_mul_inv, Matrix.one_mul] at this
              exact this
            rw [Set.indicator_of_mem hx]
            calc μ ((fun g => (g, x)) ⁻¹' T) ≤ μ ((fun g => h⁻¹ * g) ⁻¹' W) := by
                  refine measure_mono fun g hg => ?_
                  have hg2 := hO _ hg.2
                  simp only [Φ] at hg2
                  rw [of_leftMulReal_apply] at hg2
                  show hs (coeMatrixAlt ε (h⁻¹ * g) - 1) ≤ δ ^ 2
                  have := near_one (k := coeMatrixAlt ε (h⁻¹ * g)) (by positivity) (by linarith) hg2 hh2 (by
                    rw [determinant_character_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (coeMatrixAlt ε h⁻¹),
                      determinant_character_mul_inv, Matrix.mul_one])
                  rwa [show 4 * (δ / 4) = δ by ring] at this
              _ = μ W := measure_preimage_mul μ h⁻¹ W
          · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
            exact bot_le
      _ = μ W * lam (closedBall 0 ρ) := lintegral_indicator_const measurableSet_closedBall _
  have h3 : lam (closedBall 0 ρ) = ENNReal.ofReal (ρ ^ (2 * n ^ 2)) * lam (ball 0 1) := by
    rw [Measure.addHaar_closedBall lam _ hρ0, hfr]
  have hO0 : lam O ≠ 0 := by
    rw [hOv]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hB_pos.ne'
  have hOt : lam O ≠ ⊤ := measure_closedBall_lt_top.ne
  refine (ENNReal.mul_le_mul_iff_left hO0 hOt).1 ?_
  rw [← h1]
  refine h2.trans (le_of_eq ?_)
  have e : ρ ^ (2 * n ^ 2) = (4 * n * (Real.sqrt n + 1) * R / δ) ^ (2 * n ^ 2) * s ^ (2 * n ^ 2) := by
    rw [← mul_pow]
    congr 1
    rw [hρ, hs_def]
    field_simp
  rw [h3, hOv, e, ENNReal.ofReal_mul (by positivity)]
  ring
end CompanionTheory.Lime.T3
