-- Prove2me | Theorems.hex_0d.hex_71.Thm_Prove2MeProjectiveBlockingPencil_logarithmic_order
-- name    : Prove2MeProjectiveBlockingPencil.logarithmic_order
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:28:31.266481+00:00
-- url     : https://prove2.me/theorems/0d716831-3820-518e-ac6e-980c6d7285bf
-- title:
--   Uniform logarithmic order over all finite fields
-- statement:
--   For every fixed d≥2 there are positive constants c,C and a size threshold N such that, over every finite field K of cardinality q≥N, the least number of translates y=xᵈ−s needed to meet every rational projective line is between c log q and C log q. [Original source](https://arxiv.org/abs/2510.15332v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/asgarli-ghioca-yip-blocking-pencil/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/asgarli-ghioca-yip-blocking-pencil/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/AsgarliGhiocaYipComplete.lean)
-- source:
--   Asgarli, Ghioca and Yip, Blocking sets from a union of plane curves, Question 5.4, https://arxiv.org/abs/2510.15332v2

import Definitions.hex_d6.hex_03.Def_Prove2MeProjectiveBlockingPencil

open Prove2MeProjectiveBlockingPencil

open scoped BigOperators

theorem Prove2MeProjectiveBlockingPencil.logarithmic_order (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
      ∀ (K : Type) [Field K] [Fintype K], N ≤ Fintype.card K →
        c * Real.log (Fintype.card K) ≤ (minimumBlocking K d : ℝ) ∧
        (minimumBlocking K d : ℝ) ≤ C * Real.log (Fintype.card K) := by sorry
