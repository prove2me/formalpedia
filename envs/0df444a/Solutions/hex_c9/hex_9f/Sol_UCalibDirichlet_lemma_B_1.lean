-- Prove2me | solution 1 for UCalibDirichlet.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:47:35.413791+00:00
-- url     : https://prove2.me/submissions/23bf4d8d-18fb-4996-bfe1-2ecfb6a51c2b

import Mathlib
import Definitions.hex_16.hex_27.Def_UCalibDirichlet_bern

open UCalibDirichlet

namespace UCalibDirichletAux

open Finset

/-- Bernstein weight. -/
noncomputable def wB (T : ℕ) (x : ℝ) (k : ℕ) : ℝ := (T.choose k : ℝ) * x ^ k * (1 - x) ^ (T - k)

theorem bern_eq (F : ℝ → ℝ) (T : ℕ) (x : ℝ) :
    bern F T x = ∑ k ∈ range (T + 1), wB T x k * F (k / T) := rfl

theorem wB_nonneg (T : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : 0 ≤ wB T x k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem wB_sum (T : ℕ) (x : ℝ) : ∑ k ∈ range (T + 1), wB T x k = 1 := by
  have h := add_pow x (1 - x) T
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro k _
  unfold wB
  ring

theorem wB_mean (T : ℕ) (hT : 0 < T) (x : ℝ) :
    ∑ k ∈ range (T + 1), wB T x k * ((k : ℝ) / T) = x := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ T)
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_smul, bernsteinPolynomial,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_natCast, nsmul_eq_mul] at h
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have e : ∑ k ∈ range (T + 1), wB T x k * ((k : ℝ) / T) =
      (∑ k ∈ range (T + 1), (k : ℝ) * ((T.choose k : ℝ) * x ^ k * (1 - x) ^ (T - k))) / T := by
    rw [sum_div]
    apply sum_congr rfl
    intro k _
    unfold wB
    ring
  rw [e, h]
  field_simp

theorem main (T : ℕ) (hT : 2 ≤ T) (ϕ : ℝ → ℝ) (hϕ : ConcaveOn ℝ (Set.Icc 0 1) ϕ)
    (hϕ0 : ϕ 0 = 0) (hϕ1 : ϕ 1 = 0) (γ : ℝ)
    (hγmin : ∀ k : ℕ, 1 ≤ k → k < T → γ ≤ ϕ (k / T) - bern ϕ T (k / T))
    (hγ : 0 < γ)
    (f : ℝ → ℝ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ)
    (hε : ∀ x ∈ Set.Icc (0 : ℝ) 1, bern f T x - f x ≤ ε) :
    q * f 1 + (1 - q) * f 0 - f q ≤ (1 + ϕ q / γ) * ε := by
  have hTpos : 0 < T := by omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hgrid : ∀ k : ℕ, k ≤ T → ((k : ℝ) / T) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hTr).mpr (by exact_mod_cast hk)⟩
  -- ε ≥ 0
  have hb0 : bern f T 0 = f 0 := by
    rw [bern_eq, sum_eq_single 0]
    · simp [wB]
    · intro b _ hb
      simp [wB, hb]
    · simp
  have hε0 : 0 ≤ ε := by
    have := hε 0 ⟨le_rfl, zero_le_one⟩
    rw [hb0] at this
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ε / γ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have haγ : a * γ = ε := by rw [ha]; field_simp
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = f (k / T) + a * ϕ (k / T) -
      (((k : ℝ) / T) * f 1 + (1 - (k : ℝ) / T) * f 0) := ⟨_, fun _ => rfl⟩
  have hc0 : c 0 = 0 := by rw [hc]; simp [hϕ0]
  have hcT : c T = 0 := by rw [hc, div_self hTr.ne']; simp [hϕ1]
  have hchord : ∀ x, ∑ k ∈ range (T + 1), wB T x k *
      (((k : ℝ) / T) * f 1 + (1 - (k : ℝ) / T) * f 0) = x * f 1 + (1 - x) * f 0 := by
    intro x
    have : ∀ k : ℕ, wB T x k * (((k : ℝ) / T) * f 1 + (1 - (k : ℝ) / T) * f 0) =
        f 1 * (wB T x k * ((k : ℝ) / T)) + f 0 * wB T x k -
          f 0 * (wB T x k * ((k : ℝ) / T)) := fun k => by ring
    simp_rw [this]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, wB_mean T hTpos x,
      wB_sum]
    ring
  have hsumc : ∀ x, ∑ j ∈ range (T + 1), wB T x j * c j =
      bern f T x + a * bern ϕ T x - (x * f 1 + (1 - x) * f 0) := by
    intro x
    rw [bern_eq f, bern_eq ϕ, ← hchord x, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [hc]
    ring
  have hsup : ∀ k : ℕ, 1 ≤ k → k < T →
      ∑ j ∈ range (T + 1), wB T ((k : ℝ) / T) j * c j ≤ c k := by
    intro k hk1 hkT
    rw [hsumc, hc]
    have h1 := hε _ (hgrid k hkT.le)
    have h2 := hγmin k hk1 hkT
    have h3 := mul_le_mul_of_nonneg_left h2 ha0
    linarith
  have hmin : ∀ k ∈ range (T + 1), 0 ≤ c k := by
    obtain ⟨ks, hksmem, hksmin⟩ := exists_min_image (range (T + 1)) c ⟨0, by simp⟩
    suffices h : 0 ≤ c ks from fun k hk => le_trans h (hksmin k hk)
    by_contra hneg
    push_neg at hneg
    have hks0 : ks ≠ 0 := fun h0 => by rw [h0, hc0] at hneg; exact lt_irrefl _ hneg
    have hksT : ks ≠ T := fun h0 => by rw [h0, hcT] at hneg; exact lt_irrefl _ hneg
    have hle : ks ≤ T := by rw [mem_range] at hksmem; omega
    have hlt : ks < T := lt_of_le_of_ne hle hksT
    have hx := hgrid ks hle
    have hx1 : (ks : ℝ) / T < 1 := (div_lt_one hTr).mpr (by exact_mod_cast hlt)
    have h1 := hsup ks (by omega) hlt
    have h2 : wB T ((ks : ℝ) / T) 0 * (c 0 - c ks) ≤
        ∑ j ∈ range (T + 1), wB T ((ks : ℝ) / T) j * (c j - c ks) :=
      single_le_sum (f := fun j => wB T ((ks : ℝ) / T) j * (c j - c ks))
        (fun j hj => mul_nonneg (wB_nonneg T _ hx j) (sub_nonneg.mpr (hksmin j hj)))
        (by simp)
    have h3 : ∑ j ∈ range (T + 1), wB T ((ks : ℝ) / T) j * (c j - c ks) =
        ∑ j ∈ range (T + 1), wB T ((ks : ℝ) / T) j * c j - c ks := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, wB_sum, one_mul]
    have hw0 : 0 < wB T ((ks : ℝ) / T) 0 := by
      unfold wB
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      exact pow_pos (by linarith) _
    rw [hc0] at h2
    nlinarith [mul_pos hw0 (neg_pos.mpr hneg)]
  -- conclusion
  have hB := hε q hq
  have hJ : bern ϕ T q ≤ ϕ q := by
    have := hϕ.le_map_sum (t := range (T + 1)) (w := fun k => wB T q k)
      (p := fun k => (k : ℝ) / T) (fun k _ => wB_nonneg T q hq k) (wB_sum T q)
      (fun k hk => hgrid k (by rw [mem_range] at hk; omega))
    simp only [smul_eq_mul] at this
    rw [wB_mean T hTpos q] at this
    rw [bern_eq]
    exact this
  have h4 := hsumc q
  have h5 : 0 ≤ ∑ j ∈ range (T + 1), wB T q j * c j :=
    sum_nonneg fun j hj => mul_nonneg (wB_nonneg T q hq j) (hmin j hj)
  have h6 := mul_le_mul_of_nonneg_left hJ ha0
  have h7 : (1 + ϕ q / γ) * ε = ε + a * ϕ q := by rw [ha]; field_simp
  rw [h7]
  linarith

end UCalibDirichletAux

theorem solution (T : ℕ) (hT : 2 ≤ T) (ϕ : ℝ → ℝ) (hϕ : ConcaveOn ℝ (Set.Icc 0 1) ϕ)
    (hϕ0 : ϕ 0 = 0) (hϕ1 : ϕ 1 = 0) (γ : ℝ)
    (hγmin : ∀ k : ℕ, 1 ≤ k → k < T → γ ≤ ϕ (k / T) - bern ϕ T (k / T))
    (hγatt : ∃ k : ℕ, 1 ≤ k ∧ k < T ∧ ϕ (k / T) - bern ϕ T (k / T) = γ) (hγ : 0 < γ)
    (f : ℝ → ℝ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ)
    (hε : ∀ x ∈ Set.Icc (0 : ℝ) 1, bern f T x - f x ≤ ε) :
    q * f 1 + (1 - q) * f 0 - f q ≤ (1 + ϕ q / γ) * ε :=
  UCalibDirichletAux.main T hT ϕ hϕ hϕ0 hϕ1 γ hγmin hγ f q hq ε hε
