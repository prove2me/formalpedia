-- Prove2me | solution 1 for AutobidInapprox.responsive_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:19:38.011922+00:00
-- url     : https://prove2.me/submissions/94325014-352d-4d9b-8637-b1deb21c756a

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_3e.hex_0f.Thm_AutobidInapprox_seq_scale

noncomputable section
open Classical
open AutobidInapprox

namespace RSC

variable {N S : Type} [Fintype N] [Fintype S]

lemma fold_mul (s : Finset N) (f : N → ℝ) (c : ℝ) (hc : 0 < c) :
    s.fold max 0 (fun k => c * f k) = c * s.fold max 0 f := by
  have hF : 0 ≤ s.fold max 0 f := (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  apply le_antisymm
  · refine (Finset.fold_max_le _).2 ⟨by positivity, fun k hk => ?_⟩
    have : f k ≤ s.fold max 0 f := (Finset.le_fold_max _).2 (Or.inr ⟨k, hk, le_rfl⟩)
    exact mul_le_mul_of_nonneg_left this hc.le
  · have hG : 0 ≤ s.fold max 0 (fun k => c * f k) := (Finset.le_fold_max 0).2 (Or.inl le_rfl)
    have : s.fold max 0 f ≤ s.fold max 0 (fun k => c * f k) / c := by
      refine (Finset.fold_max_le _).2 ⟨by positivity, fun k hk => ?_⟩
      rw [le_div_iff₀ hc]
      have : c * f k ≤ s.fold max 0 (fun k => c * f k) :=
        (Finset.le_fold_max _).2 (Or.inr ⟨k, hk, le_rfl⟩)
      linarith
    rw [le_div_iff₀ hc] at this
    linarith

lemma ho_scale (I : Instance N S) (η : ℝ) (hη : 0 < η) (mm : N → ℝ) (i : N) (j : S) :
    (I.scale η).highestOther mm i j = η * I.highestOther mm i j := by
  unfold Instance.highestOther
  rw [← fold_mul _ _ η hη]
  congr 1
  funext k
  simp only [Instance.bid, Instance.scale]
  ring

lemma pd_scale (I : Instance N S) (η : ℝ) (hη : 0 < η) (i : N) (mi : ℝ) :
    (I.scale η).PacingDominated i mi ↔ I.PacingDominated i mi := by
  unfold Instance.PacingDominated
  simp only [Instance.scale]
  constructor
  · rintro ⟨m', h1, h2, h⟩
    refine ⟨m', h1, h2, fun mo hmo j hj i' hi' => ?_⟩
    have := h mo hmo j (fun k hk => by
      have := hj k hk
      nlinarith) i' hi'
    nlinarith
  · rintro ⟨m', h1, h2, h⟩
    refine ⟨m', h1, h2, fun mo hmo j hj i' hi' => ?_⟩
    have := h mo hmo j (fun k hk => by
      have := hj k hk
      have e1 : mo k * (η * I.val k j) = η * (mo k * I.val k j) := by ring
      have e2 : m' * (η * I.val i j) = η * (m' * I.val i j) := by ring
      rw [e1, e2] at this
      exact le_of_mul_le_mul_left this hη) i' hi'
    nlinarith

lemma msafe_scale (I : Instance N S) (η : ℝ) (hη : 0 < η) (μ : ℝ) (i : N) :
    (I.scale η).msafe μ i = I.msafe μ i := by
  unfold Instance.msafe
  congr 2
  ext mi
  simp only [Set.mem_ofPred_eq, pd_scale I η hη]

lemma ratio_scale (I : Instance N S) (η : ℝ) (hη : 0 < η) (m : ℕ → N → ℝ)
    (x : ℕ → N → S → ℝ) (i : N) (t : ℕ) :
    (I.scale η).ratio m x i t = I.ratio m x i t := by
  have hV : (I.scale η).cumValue x i t = η * I.cumValue x i t := by
    unfold Instance.cumValue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Instance.scale]; ring
  have hP : (I.scale η).cumPayment m x i t = η * I.cumPayment m x i t := by
    unfold Instance.cumPayment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ho_scale I η hη]; ring
  unfold Instance.ratio
  rw [hV, hP, ENNReal.ofReal_mul hη.le, ENNReal.ofReal_mul hη.le]
  exact ENNReal.mul_div_mul_left _ _ (by simpa using hη) ENNReal.ofReal_ne_top

end RSC

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (η : ℝ)
    (hη : 0 < η) (T : ℕ) (α β μ : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    (∀ i, (I.scale η).msafe μ i = I.msafe μ i) ∧
    (∀ i t, (I.scale η).ratio m x i t = I.ratio m x i t) ∧
    ((I.scale η).IsResponsive T α (η * β) μ m x ↔ I.IsResponsive T α β μ m x) := by
  have hms := RSC.msafe_scale I η hη μ
  have hr := RSC.ratio_scale I η hη m x
  refine ⟨hms, hr, ?_⟩
  unfold Instance.IsResponsive
  have hM : (I.scale η).M = I.M := rfl
  rw [(seq_scale I η hη T β m x).1]
  simp only [hms, hr, hM]
