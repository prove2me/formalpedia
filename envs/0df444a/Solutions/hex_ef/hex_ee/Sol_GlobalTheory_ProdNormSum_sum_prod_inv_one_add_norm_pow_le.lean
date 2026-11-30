-- Prove2me | solution 1 for GlobalTheory.ProdNormSum.sum_prod_inv_one_add_norm_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:48.582804+00:00
-- url     : https://prove2.me/submissions/ec05d43f-c851-41f5-8ccd-11837e2992d9

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
import Theorems.hex_6d.hex_38.Thm_GlobalTheory_ProdNormSum_integral_inv_one_add_norm_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum
namespace GlobalTheory.ProdNormSum
theorem _root_.solution (ι : Type) [Fintype ι] (n : ℕ) (hn : 1 ≤ n)
    (s : Finset (ι → EuclideanSpace ℂ (Fin n)))
    (hsep : ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → ∃ τ, 1 ≤ ‖w τ - w' τ‖) :
    ∑ w ∈ s, ∏ τ, ((1 + ‖w τ‖) ^ (2 * n + 4))⁻¹ ≤
      ((3 / 2) ^ (2 * n + 4) * ((n : ℝ) / 2 * 4 ^ n)) ^ Fintype.card ι := by
  classical
  set h : EuclideanSpace ℂ (Fin n) → ℝ := fun x => ((1 + ‖x‖) ^ (2 * n + 4))⁻¹ with hh
  set G : (ι → EuclideanSpace ℂ (Fin n)) → ℝ := fun u => ∏ τ, h (u τ) with hG
  set B : (ι → EuclideanSpace ℂ (Fin n)) → Set (ι → EuclideanSpace ℂ (Fin n)) :=
    fun w => Set.univ.pi (fun τ => ball (w τ) (1 / 2)) with hB
  set vb : ℝ := (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (1 / 2)) with hvb
  set c : ℝ := (3 / 2) ^ (2 * n + 4) with hc
  set d : ℕ := Fintype.card ι with hd
  obtain ⟨hint, hintle⟩ := integral_inv_one_add_norm_pow_le n hn
  have hvb0 : 0 < vb := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_lt_top.ne
  have hh0 : ∀ x, 0 ≤ h x := fun x => by simp only [hh]; positivity
  have hG0 : ∀ u, 0 ≤ G u := fun u => Finset.prod_nonneg fun τ _ => hh0 _
  have hBmeas : ∀ w, MeasurableSet (B w) := fun w => MeasurableSet.univ_pi fun _ => measurableSet_ball
  have hBvol : ∀ w, volume (B w) = ∏ τ : ι, volume (ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)) := by
    intro w
    simp only [hB, volume_pi_pi]
    exact Finset.prod_congr rfl fun τ _ => Measure.addHaar_ball_center _ _ _
  have hBfin : ∀ w, volume (B w) ≠ ⊤ := fun w => by
    rw [hBvol]; exact ENNReal.prod_ne_top fun _ _ => measure_ball_lt_top.ne
  have hBreal : ∀ w, (volume : Measure (ι → EuclideanSpace ℂ (Fin n))).real (B w) = vb ^ d := by
    intro w
    simp only [Measure.real, hBvol, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, hvb, hd,
      ENNReal.toReal_pow]
  have hGint : Integrable G := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => h) (fun _ => hint)
  have hGeq : ∫ u, G u = (∫ x, h x) ^ d := integral_fintype_prod_volume_eq_pow h

  have hpt : ∀ w, ∀ u ∈ B w, ∏ τ, h (w τ) ≤ c ^ d * G u := by
    intro w u hu
    have hu' : ∀ τ, u τ ∈ ball (w τ) (1 / 2) := fun τ => hu τ (Set.mem_univ τ)
    have : ∀ τ, h (w τ) ≤ c * h (u τ) := by
      intro τ
      have hd' : ‖u τ‖ ≤ ‖w τ‖ + 1 / 2 := by
        have := mem_ball.1 (hu' τ)
        rw [dist_eq_norm] at this
        have := norm_le_insert' (u τ) (w τ)
        linarith [norm_sub_rev (u τ) (w τ)]
      have h1 : 1 + ‖u τ‖ ≤ 3 / 2 * (1 + ‖w τ‖) := by linarith [norm_nonneg (w τ)]
      simp only [hh, hc]
      rw [← inv_inv ((3 / 2 : ℝ) ^ (2 * n + 4)), ← mul_inv, inv_le_inv₀ (by positivity) (by positivity),
        ← inv_pow, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [inv_mul_le_iff₀ (by norm_num)]
      linarith
    calc ∏ τ, h (w τ) ≤ ∏ τ, (c * h (u τ)) :=
          Finset.prod_le_prod (fun τ _ => hh0 _) fun τ _ => this τ
      _ = c ^ d * G u := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hbox : ∀ w, (∏ τ, h (w τ)) * vb ^ d ≤ ∫ u in B w, c ^ d * G u := by
    intro w
    have e : (∏ τ, h (w τ)) * vb ^ d = ∫ u in B w, (∏ τ, h (w τ)) := by
      rw [setIntegral_const, hBreal, smul_eq_mul, mul_comm]
    rw [e]
    exact setIntegral_mono_on (integrableOn_const (hBfin w)) ((hGint.const_mul _).integrableOn)
      (hBmeas w) (hpt w)
  have hdisj : (s : Set (ι → EuclideanSpace ℂ (Fin n))).Pairwise (Function.onFun Disjoint B) := by
    intro w hw w' hw' hne
    obtain ⟨τ, hτ⟩ := hsep w hw w' hw' hne
    refine Set.disjoint_left.2 fun u hu hu' => ?_
    have a := mem_ball.1 (hu τ (Set.mem_univ τ))
    have b := mem_ball.1 (hu' τ (Set.mem_univ τ))
    have := dist_triangle_left (w τ) (w' τ) (u τ)
    rw [dist_eq_norm] at this
    linarith
  have hsum : (∑ w ∈ s, ∏ τ, h (w τ)) * vb ^ d ≤ c ^ d * (∫ x, h x) ^ d := by
    rw [Finset.sum_mul]
    calc ∑ w ∈ s, (∏ τ, h (w τ)) * vb ^ d ≤ ∑ w ∈ s, ∫ u in B w, c ^ d * G u :=
          Finset.sum_le_sum fun w _ => hbox w
      _ = ∫ u in ⋃ w ∈ s, B w, c ^ d * G u :=
          (integral_biUnion_finset s (fun w _ => hBmeas w) hdisj
            (fun w _ => (hGint.const_mul _).integrableOn)).symm
      _ ≤ ∫ u, c ^ d * G u :=
          setIntegral_le_integral (hGint.const_mul _)
            (Eventually.of_forall fun u => mul_nonneg (by positivity) (hG0 u))
      _ = c ^ d * (∫ x, h x) ^ d := by rw [integral_const_mul, hGeq]
  have hI0 : 0 ≤ ∫ x, h x := integral_nonneg hh0
  have hfin : c ^ d * (∫ x, h x) ^ d ≤ (c * ((n : ℝ) / 2 * 4 ^ n)) ^ d * vb ^ d := by
    rw [← mul_pow, ← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hintle (by positivity)) _
  have hpos : 0 < vb ^ d := pow_pos hvb0 _
  exact le_of_mul_le_mul_right (hsum.trans hfin) hpos
end GlobalTheory.ProdNormSum
