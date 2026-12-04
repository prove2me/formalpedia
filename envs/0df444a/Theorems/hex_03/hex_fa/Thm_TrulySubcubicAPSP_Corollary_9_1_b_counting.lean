-- Prove2me | Theorems.hex_03.hex_fa.Thm_TrulySubcubicAPSP_Corollary_9_1_b_counting
-- name    : TrulySubcubicAPSP.Corollary_9_1_b_counting
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-04T17:00:14.680732+00:00
-- url     : https://prove2.me/theorems/03fa73f2-5fb0-5c4e-9b2e-95b133579ec9
-- title:
--   Theorem A / Corollary 9.1(b) — the H(1/14, 0.077) counting interface
-- statement:
--   Paper v1, Definition 2.1 and Corollary 9.1(b), in the explicit N >= D^14 regime: for every polynomial entry bound nu, one deterministic word-RAM program, width constant and constant c compute, for all 2 <= D with D^14 <= N and every set W of at most N^2/sqrt(D) positions, the entries (XY)[a,b] = sum_k X[a,k] Y[k,b] of an N x D by D x N integer product within c N^2 / D^0.077 steps. This is H(1/14, 0.077), the matrix-theoretic engine of the paper.
-- source:
--   https://arxiv.org/abs/2610.17420v1, Theorem A, Definition 2.1, Theorem 7.4, Corollary 9.1(b), Section 2

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_9_1_b_counting :
    ∀ ν : Nat, ∃ (P : List Instr) (b c : Nat),
      ∀ (N D : Nat), 2 ≤ D → D ^ 14 ≤ N →
      ∀ (X : Fin N → Fin D → Int) (Y : Fin D → Fin N → Int)
        (W : List (Fin N × Fin N)),
        W.length ≤ N ^ 2 / Nat.sqrt D →
        (∀ i : Fin N, ∀ j : Fin D, (X i j).natAbs ≤ N ^ ν) →
        (∀ j : Fin D, ∀ i : Fin N, (Y j i).natAbs ≤ N ^ ν) →
        ∀ word ≥ b * (Nat.log2 N + 1),
          ∃ t : Nat, (t : ℝ) ≤ (c : ℝ) * (N : ℝ) ^ 2 / (D : ℝ) ^ (0.077 : ℝ) ∧
            ∃ m : Int → BitVec word,
              let input : List Int :=
                (D : Int) ::
                  ((List.ofFn fun i : Fin N => List.ofFn fun j : Fin D => X i j).flatten ++
                   (List.ofFn fun j : Fin D => List.ofFn fun i : Fin N => Y j i).flatten ++
                   W.flatMap (fun p => [(p.1.val : Int), (p.2.val : Int)]))
              exec P t 0 (loadWords word ((N : Int) :: input)) = some (true, m) ∧
              ∀ p : Fin W.length,
                (m (1 + input.length + p.val : Nat)).toInt =
                  ∑ k : Fin D, X (W.get p).1 k * Y k (W.get p).2 := by
  sorry
