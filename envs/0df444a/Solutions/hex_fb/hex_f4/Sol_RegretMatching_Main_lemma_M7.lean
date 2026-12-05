-- Prove2me | solution 1 for RegretMatching.Main.lemma_M7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:54.594255+00:00
-- url     : https://prove2.me/submissions/9557c188-c280-4493-96a8-c27b6e485f0c

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

open scoped BigOperators

namespace LazyM7

variable {m : ℕ}

private noncomputable def avg (P : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → ℝ) (i : Fin m) : ℝ := ∑ j, P i j * f j

private theorem avg_sub (P : Matrix (Fin m) (Fin m) ℝ) (f g : Fin m → ℝ) (i : Fin m) :
    avg P (fun j => f j - g j) i = avg P f i - avg P g i := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

private theorem variance (P : Matrix (Fin m) (Fin m) ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (f : Fin m → ℝ) (i : Fin m) (c : ℝ) (hc : c ≤ P i i) :
    c * (avg P f i - f i)^2 ≤ avg P (fun j => (f j)^2) i - (avg P f i)^2 := by
  let u := avg P f i
  calc
    c * (u - f i)^2 ≤ P i i * (u - f i)^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ ∑ j, P i j * (u - f j)^2 :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hp i j) (sq_nonneg (u - f j))) (Finset.mem_univ i)
    _ = ∑ j, (P i j * (f j)^2 - (P i j * f j) * (2*u) + P i j * u^2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j, P i j * (f j)^2) - (∑ j, P i j * f j) * (2*u) + (∑ j, P i j) * u^2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = avg P (fun j => (f j)^2) i - u^2 := by
      rw [hr i]
      change avg P (fun j => (f j)^2) i - u * (2*u) + 1 * u^2 = _
      ring

private noncomputable def col (P : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) (n : ℕ) : Fin m → ℝ :=
  Nat.rec (motive := fun _ => Fin m → ℝ) (fun i => if i = k then 1 else 0)
    (fun _ f => avg P f) n

private theorem col_pow (P : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) (n : ℕ) :
    ∀ i, col P k n i = (P^n) i k := by
  induction n with
  | zero => intro i; simp [col, Matrix.one_apply]
  | succ n ih =>
    intro i
    change (∑ j, P i j * col P k n j) = (P^(n+1)) i k
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih]

private theorem energy (P : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) (β : ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (hb : 0 < β) (hd : ∀ i, β ≤ P i i) (n : ℕ) :
    ∀ i, ((n : ℝ)+1) * β * (col P k (n+1) i - col P k n i)^2 ≤
      col P k (n+1) i - (col P k (n+1) i)^2 := by
  induction n with
  | zero =>
    intro i
    have hs : (fun j => (col P k 0 j)^2) = col P k 0 := by
      funext j
      by_cases he : j = k <;> simp [col, he]
    have h := variance P hp hr (col P k 0) i β (hd i)
    rw [hs] at h
    have h₁ : col P k (0+1) = avg P (col P k 0) := rfl
    rw [h₁]
    simpa only [Nat.cast_zero, zero_add, one_mul] using h
  | succ n ih =>
    intro i
    let x := col P k n
    let y := col P k (n+1)
    let d := fun j => y j - x j
    let b := ((n : ℝ)+1) * β
    have hb' : 0 ≤ b := by dsimp [b]; positivity
    have hdiff : avg P d i = avg P y i - y i := avg_sub P y x i
    have hj : (avg P d i)^2 ≤ avg P (fun j => (d j)^2) i := by
      have h := variance P hp hr d i 0 (hp i i)
      linarith only [h]
    have hcarry := mul_le_mul_of_nonneg_left hj hb'
    rw [hdiff] at hcarry
    have havg : b * avg P (fun j => (d j)^2) i ≤ avg P y i - avg P (fun j => (y j)^2) i := by
      calc
        _ = ∑ j, P i j * (b * (d j)^2) := by
          unfold avg
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ ≤ avg P (fun j => y j - (y j)^2) i := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (ih j) (hp i j)
        _ = _ := avg_sub P y (fun j => (y j)^2) i
    have hfresh := variance P hp hr y i β (hd i)
    rw [Nat.cast_succ]
    change (((n : ℝ)+1+1) * β) * (avg P y i - y i)^2 ≤ avg P y i - (avg P y i)^2
    calc
      _ = b * (avg P y i - y i)^2 + β * (avg P y i - y i)^2 := by dsimp [b]; ring
      _ ≤ _ := by linarith only [hcarry, havg, hfresh]

end LazyM7

open LazyM7

theorem solution :
    ∀ β : ℝ, 0 < β → ∃ C : ℝ, ∀ (m : ℕ) (Pi_ : Matrix (Fin m) (Fin m) ℝ),
      (∀ j k, 0 ≤ Pi_ j k) → (∀ j, ∑ k, Pi_ j k = 1) → (∀ j, β ≤ Pi_ j j) →
      ∀ w : ℕ, 1 ≤ w → ∀ j k, |(Pi_ ^ (w + 1) - Pi_ ^ w) j k| ≤ C / Real.sqrt w := by
  intro β hb
  refine ⟨(1/2) / Real.sqrt β, ?_⟩
  intro m P hp hr hd w hw i k
  let u := (P^(w+1)) i k
  let d := u - (P^w) i k
  have h := energy P k β hp hr hb hd w i
  simp only [col_pow] at h
  change ((w : ℝ)+1) * β * d^2 ≤ u - u^2 at h
  have hsmall : (w : ℝ) * β * d^2 ≤ (1/2:ℝ)^2 := by
    nlinarith only [h, sq_nonneg (u-1/2), mul_nonneg hb.le (sq_nonneg d)]
  have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hs : (|d| * Real.sqrt w * Real.sqrt β)^2 ≤ (1/2:ℝ)^2 := by
    simpa only [mul_pow, sq_abs, Real.sq_sqrt hw'.le, Real.sq_sqrt hb.le, mul_comm, mul_left_comm, mul_assoc] using hsmall
  change |d| ≤ ((1/2) / Real.sqrt β) / Real.sqrt w
  apply (le_div_iff₀ (Real.sqrt_pos.2 hw')).2
  apply (le_div_iff₀ (Real.sqrt_pos.2 hb)).2
  nlinarith only [hs, sq_nonneg (|d| * Real.sqrt w * Real.sqrt β - 1/2)]
