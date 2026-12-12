-- Prove2me | solution 1 for OddTotientMoebius.sum_odd_totient
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T19:10:11.206456+00:00
-- url     : https://prove2.me/submissions/7d573007-ecb1-49cd-b224-726b8d3da5b1

import Mathlib

open ArithmeticFunction
open scoped BigOperators

namespace OddTotientMoebius

private abbrev Odds (H : ℕ) := (Finset.Icc 1 H).filter Odd

private theorem sum_initial_odds (L : ℕ) :
    ∑ i ∈ Finset.range L, (2 * (i : ℤ) + 1) = (L : ℤ) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_odds (H : ℕ) :
    ∑ i ∈ Odds H, (i : ℤ) = (((H + 1) / 2 : ℕ) : ℤ) ^ 2 := by
  let L := (H + 1) / 2
  calc
    _ = ∑ i ∈ Finset.range L, (2 * (i : ℤ) + 1) := by
      symm
      refine Finset.sum_bij' (fun i _ => 2 * i + 1) (fun j _ => j / 2) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        have hin := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [L] at hin; omega⟩, ⟨i, by omega⟩⟩
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).1
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hj).2
        have hbound := (Finset.mem_Icc.mp hj').2
        apply Finset.mem_range.mpr
        dsimp [L]
        omega
      · intro i _
        omega
      · intro j hj
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hj).2
        omega
      · intro i _
        push_cast
        rfl
    _ = _ := sum_initial_odds L

private theorem totient_as_moebius :
    ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (x.2 : ℤ) = (n.totient : ℤ) := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (n.totient : ℤ)) (g := fun n => (n : ℤ))).mp
  intro n _
  exact_mod_cast Nat.sum_totient n

private theorem divisor_fiber (H n : ℕ) (hn : n ∈ Odds H) :
    n.divisorsAntidiagonal =
      (((Odds H) ×ˢ (Odds H)).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ H)).filter
        (fun x : ℕ × ℕ => x.1 * x.2 = n) := by
  have hn' := Finset.mem_filter.mp hn
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Icc.mp hn'.1).1
    omega
  have hnH := (Finset.mem_Icc.mp hn'.1).2
  ext x
  simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨hprod, _⟩
    have hoa := Nat.odd_mul.mp (hprod ▸ hn'.2)
    have h₁ : x.1 ∣ n := ⟨x.2, hprod.symm⟩
    have h₂ : x.2 ∣ n := ⟨x.1, by rw [mul_comm]; exact hprod.symm⟩
    have hp₁ : 1 ≤ x.1 := by
      by_contra! hz
      have hzero : x.1 = 0 := by omega
      simp [hzero, hn0.symm] at hprod
    have hp₂ : 1 ≤ x.2 := by
      by_contra! hz
      have hzero : x.2 = 0 := by omega
      simp [hzero, hn0.symm] at hprod
    exact ⟨⟨⟨⟨⟨hp₁, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h₁).trans hnH⟩, hoa.1⟩,
      ⟨⟨hp₂, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h₂).trans hnH⟩, hoa.2⟩⟩,
      hprod.le.trans hnH⟩, hprod⟩
  · rintro ⟨_, hprod⟩
    exact ⟨hprod, hn0⟩

private theorem row_filter (H d : ℕ) (hd : d ∈ Odds H) :
    (Odds H).filter (fun k => d * k ≤ H) = Odds (H / d) := by
  have hd0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  ext k
  have hiff : d * k ≤ H ↔ k ≤ H / d := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le (by omega : 0 < d)]
  simp only [Finset.mem_filter, Finset.mem_Icc, hiff]
  constructor
  · rintro ⟨⟨⟨hk0, _⟩, hodd⟩, hle⟩
    exact ⟨⟨hk0, hle⟩, hodd⟩
  · rintro ⟨⟨hk0, hle⟩, hodd⟩
    exact ⟨⟨⟨hk0, hle.trans (Nat.div_le_self H d)⟩, hodd⟩, hle⟩

/-- Exact finite Möbius expression for the totient sum over positive odd integers. -/
theorem sum_odd_totient (H : ℕ) :
    ∑ s ∈ (Finset.Icc 1 H).filter Odd, (s.totient : ℤ) =
      ∑ d ∈ (Finset.Icc 1 H).filter Odd,
        ArithmeticFunction.moebius d * ((((H / d) + 1) / 2 : ℕ) : ℤ) ^ 2 := by
  let W := ((Odds H) ×ˢ (Odds H)).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ H)
  let w : ℕ × ℕ → ℤ := fun x => ArithmeticFunction.moebius x.1 * (x.2 : ℤ)
  have maps : ∀ x ∈ W, x.1 * x.2 ∈ Odds H := by
    intro x hx
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
    obtain ⟨hr₁, ho₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hr₂, ho₂⟩ := Finset.mem_filter.mp h₂
    have hp₁ := (Finset.mem_Icc.mp hr₁).1
    have hp₂ := (Finset.mem_Icc.mp hr₂).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (by omega) (by omega), hle⟩, Nat.odd_mul.mpr ⟨ho₁, ho₂⟩⟩
  calc
    ∑ s ∈ Odds H, (s.totient : ℤ) =
      ∑ s ∈ Odds H, ∑ x ∈ W with x.1 * x.2 = s, w x := by
        apply Finset.sum_congr rfl
        intro s hs
        have hs0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
        rw [← divisor_fiber H s hs]
        exact (totient_as_moebius s (by omega)).symm
    _ = ∑ x ∈ W, w x := Finset.sum_fiberwise_of_maps_to maps w
    _ = ∑ d ∈ Odds H, ∑ k ∈ Odds H with d * k ≤ H,
        ArithmeticFunction.moebius d * (k : ℤ) := by
        rw [show W = ((Odds H) ×ˢ (Odds H)).filter
          (fun x : ℕ × ℕ => x.1 * x.2 ≤ H) from rfl,
          Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_filter (fun k : ℕ => d * k ≤ H)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [row_filter H d hd, ← Finset.mul_sum, sum_odds]

end OddTotientMoebius

theorem solution (H : ℕ) :
    ∑ s ∈ (Finset.Icc 1 H).filter Odd, (s.totient : ℤ) =
      ∑ d ∈ (Finset.Icc 1 H).filter Odd,
        ArithmeticFunction.moebius d * ((((H / d) + 1) / 2 : ℕ) : ℤ) ^ 2 := by
  exact OddTotientMoebius.sum_odd_totient H
