-- Prove2me | solution 1 for DelegatedMenuCore.bernstein_convex_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:01:19.269276+00:00
-- url     : https://prove2.me/submissions/551b85a0-c385-4d85-a7fa-0d1b45d3ad3e

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore

theorem solution (d : Nat) (m x y : Int) (c : Nat → Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : ∀ k, k ≤ d → m ≤ c k) :
    m * sumTo d (fun k => bernTerm d k x y) ≤ sumTo d (fun k => c k * bernTerm d k x y) := by
  have hipow_nn : ∀ (z : Int), 0 ≤ z → ∀ n : Nat, 0 ≤ ipow z n := by
    intro z hz n; induction n with
    | zero => unfold ipow; omega
    | succ n ih => unfold ipow; exact Int.mul_nonneg hz ih
  have hmul : ∀ (q : Nat) (f : Nat → Int), m * sumTo q f = sumTo q (fun k => m * f k) := by
    intro q f; induction q with
    | zero => rfl
    | succ q ih => unfold sumTo; rw [Int.mul_add, ih]
  have hle : ∀ (q : Nat) (f g : Nat → Int), (∀ k, k ≤ q → f k ≤ g k) → sumTo q f ≤ sumTo q g := by
    intro q f g hfg; induction q with
    | zero => unfold sumTo; exact hfg 0 (Nat.le_refl 0)
    | succ q ih =>
      unfold sumTo
      have h1 := ih (fun k hk => hfg k (Nat.le_trans hk (Nat.le_succ q)))
      have h2 := hfg (q + 1) (Nat.le_refl (q + 1))
      omega
  rw [hmul]
  apply hle
  intro k hk
  have hb : 0 ≤ bernTerm d k x y := by
    unfold bernTerm
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg (hipow_nn x hx k) (hipow_nn y hy (d - k)))
  have hdiff : 0 ≤ (c k - m) * bernTerm d k x y := Int.mul_nonneg (by have := hm k hk; omega) hb
  rw [Int.sub_mul] at hdiff
  omega
