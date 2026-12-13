-- Prove2me | solution 1 for MindUploadingTheory.mut23_spectral_projection_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T11:11:46.145723+00:00
-- url     : https://prove2.me/submissions/7ba4614c-a35e-49b0-bb89-ca995a75f5d5

import Mathlib
import Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
open scoped BigOperators
open MeasureTheory Set Filter
namespace MindUploadingTheory

lemma mut_size_le {n : ℕ} (w v : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, |w i| ≤ c * |v i|) : MUT_ModalSize w ≤ c * MUT_ModalSize v := by
  unfold MUT_ModalSize
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := h i
  have h2 : |w i| ^ 2 ≤ (c * |v i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  exact h2

lemma mut_size_eq {n : ℕ} (w : Fin n → ℝ) :
    MUT_ModalSize w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold MUT_ModalSize
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [sq_abs]

lemma mut_exp_int (r t B : ℝ) (hr : 0 < r) :
    ∫ s in (0:ℝ)..t, Real.exp (-r * (t - s)) * B = (B / r) * (1 - Real.exp (-r * t)) := by
  have : ∀ s ∈ Set.uIcc (0:ℝ) t, HasDerivAt (fun s => Real.exp (-r * (t - s)) * B / r)
      (Real.exp (-r * (t - s)) * B) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -r * (t - s)) r s := by
      have := ((hasDerivAt_id s).const_sub t).const_mul (-r)
      simpa using this
    have h2 := (h1.exp).mul_const B |>.div_const r
    exact h2.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this]
  · simp only [sub_zero, sub_self, mul_zero, Real.exp_zero]
    field_simp
  · apply Continuous.intervalIntegrable
    fun_prop

end MindUploadingTheory

theorem solution {n : ℕ} (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i) (hsort : Monotone rates)
    (k : ℕ) (hk : k < n) (A B t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (a : Fin n → ℝ) (ha : MindUploadingTheory.MUT_ModalSize a ≤ A)
    (u : ℝ → Fin n → ℝ) (hu : Continuous u)
    (hub : ∀ s ∈ Set.Icc (0 : ℝ) t, MindUploadingTheory.MUT_ModalSize (u s) ≤ B) :
    MindUploadingTheory.MUT_ModalSize (MindUploadingTheory.MUT_ModalState rates a u t -
      MindUploadingTheory.MUT_HeadProjection k (MindUploadingTheory.MUT_ModalState rates a u t)) ≤
    MindUploadingTheory.MUT_ModalEnvelope (rates ⟨k,hk⟩) A B t := by
  open MindUploadingTheory in
  set r := rates ⟨k, hk⟩ with hr
  have hr0 : 0 < r := hrates _
  have hmono : ∀ i : Fin n, k ≤ i.val → r ≤ rates i := fun i hi => hsort (by
    show k ≤ i.val; exact hi)
  let F : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    (fun i => if k ≤ i.val then Real.exp (-(rates i) * t) * a i else 0)
  let G : ℝ → EuclideanSpace ℝ (Fin n) := fun s => WithLp.toLp 2
    (fun i => if k ≤ i.val then Real.exp (-(rates i) * (t - s)) * u s i else 0)
  have hGc : Continuous G := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    by_cases h : k ≤ i.val
    · simp only [h, if_true]
      have : Continuous fun s => u s i := (continuous_apply i).comp hu
      fun_prop
    · simp only [h, if_false]; exact continuous_const
  have hcoord : ∀ i : Fin n, (∫ s in (0:ℝ)..t, G s) i = ∫ s in (0:ℝ)..t, (G s) i := by
    intro i
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
      (hGc.intervalIntegrable (μ := volume) 0 t)
    exact (by simpa using this : _ = _).symm
  have hy : WithLp.toLp 2 (MUT_ModalState rates a u t -
      MUT_HeadProjection k (MUT_ModalState rates a u t)) = F + ∫ s in (0:ℝ)..t, G s := by
    ext i
    rw [PiLp.add_apply, hcoord]
    simp only [F, G, MUT_ModalState, MUT_HeadProjection, PiLp.toLp_apply, Pi.sub_apply]
    by_cases h : k ≤ i.val
    · have h' : ¬ i.val < k := by omega
      simp [h, h']
    · have h' : i.val < k := by omega
      simp [h, h']
  have hF : ‖F‖ ≤ Real.exp (-r * t) * A := by
    have : MUT_ModalSize (fun i => if k ≤ i.val then Real.exp (-(rates i) * t) * a i else 0)
        ≤ Real.exp (-r * t) * MUT_ModalSize a := by
      apply mut_size_le _ _ _ (Real.exp_pos _).le
      intro i
      by_cases h : k ≤ i.val
      · simp only [h, if_true, abs_mul, Real.abs_exp]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        have := hmono i h
        nlinarith
      · simp [h]; positivity
    rw [← mut_size_eq] at *
    calc _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
  have hG : ∀ s ∈ Set.Ioc (0:ℝ) t, ‖G s‖ ≤ Real.exp (-r * (t - s)) * B := by
    intro s hs
    have hs' : 0 ≤ t - s := by linarith [hs.2]
    have hub' := hub s ⟨hs.1.le, hs.2⟩
    have : MUT_ModalSize (fun i => if k ≤ i.val then Real.exp (-(rates i) * (t - s)) * u s i else 0)
        ≤ Real.exp (-r * (t - s)) * MUT_ModalSize (u s) := by
      apply mut_size_le _ _ _ (Real.exp_pos _).le
      intro i
      by_cases h : k ≤ i.val
      · simp only [h, if_true, abs_mul, Real.abs_exp]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        have := hmono i h
        nlinarith
      · simp [h]; positivity
    have e := mut_size_eq (fun i => if k ≤ i.val then Real.exp (-(rates i) * (t - s)) * u s i else 0)
    calc ‖G s‖ = _ := e.symm
      _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hub' (Real.exp_pos _).le
  have hI : ‖∫ s in (0:ℝ)..t, G s‖ ≤ ∫ s in (0:ℝ)..t, Real.exp (-r * (t - s)) * B := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht
    · exact Filter.Eventually.of_forall hG
    · apply Continuous.intervalIntegrable
      fun_prop
  rw [mut_exp_int r t B hr0] at hI
  rw [mut_size_eq, hy]
  calc _ ≤ ‖F‖ + ‖∫ s in (0:ℝ)..t, G s‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hF hI
    _ = _ := by unfold MindUploadingTheory.MUT_ModalEnvelope; ring
