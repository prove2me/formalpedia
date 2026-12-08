-- Prove2me | solution 1 for HKOT23.FiniteDecoder.hkot_sample_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T18:55:31.242268+00:00
-- url     : https://prove2.me/submissions/99a2556c-a563-4ca0-89b6-63c750292eac

import Mathlib

set_option autoImplicit false
set_option linter.all false

namespace HKOT23.FiniteDecoder

theorem powerOfTwo_window (x : ℝ) (hx : 1 ≤ x) :
    ∃ h : ℕ, x ≤ (2 : ℝ)^h ∧ (2 : ℝ)^h ≤ 4*x := by
  let n := ⌈x⌉₊
  let h := Nat.clog 2 n
  have hn : (n : ℝ) ≤ 2*x := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    change (n : ℝ) < x + 1 at H
    linarith
  have hl : x ≤ (n : ℝ) := Nat.le_ceil _
  have E : n ≤ (2 : ℕ)^h := Nat.le_pow_clog (by decide) n
  have hu : (2 : ℕ)^h ≤ 2*n := by
    cases hh : h with
    | zero =>
      simp only [pow_zero]
      have hnp : 1 ≤ n := by exact_mod_cast hx.trans hl
      omega
    | succ i =>
      have H : (2 : ℕ)^i < n :=
        (Nat.lt_clog_iff_pow_lt (by decide)).mp (show i < Nat.clog 2 n from by
          change i < h
          omega)
      rw [pow_succ]
      omega
  refine ⟨h,hl.trans ?_,?_⟩
  · exact_mod_cast E
  · have H : (2 : ℝ)^h ≤ 2*(n:ℝ) := by exact_mod_cast hu
    linarith

theorem _root_.solution (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1/2) :
    let r₀ := Real.sqrt τ/2000
    ∃ h : ℕ, 16*145920*(204*(d:ℝ))/r₀^2 ≤ (2:ℝ)^h ∧
      (2:ℝ)^h ≤ (4*16*145920*204*4000000)*(d:ℝ)/τ := by
  intro r₀
  let x := 16*145920*(204*(d:ℝ))/r₀^2
  have hr : r₀^2 = τ/4000000 := by
    unfold r₀
    rw [div_pow, Real.sq_sqrt hτ.le]
    norm_num
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hx : 1 ≤ x := by
    unfold x
    rw [hr, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨h,hl,hu⟩ := powerOfTwo_window x hx
  refine ⟨h,hl,hu.trans_eq ?_⟩
  unfold x
  rw [hr]
  ring

end HKOT23.FiniteDecoder
