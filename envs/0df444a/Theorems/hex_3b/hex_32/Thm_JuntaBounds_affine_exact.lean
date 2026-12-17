-- Prove2me | Theorems.hex_3b.hex_32.Thm_JuntaBounds_affine_exact
-- name    : JuntaBounds.affine_exact
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:35:59.18664+00:00
-- url     : https://prove2.me/theorems/3b32a848-d3d3-510b-8965-c3f97451c546
-- title:
--   EXACT lower · Square-root term
-- statement:
--   For fixed $1\le\ell\le k/2$, obtain normalized signed witnesses with norm at least $c\sqrt{k/\ell}$ in every sufficiently large dimension, with $c>0$ absolute.
-- source:
--   A Tight Adversary Lower Bound for Learning EXACTℓ Junta (exact_proof-9.pdf), §§2–3

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.affine_exact :
    ∃ c : ℝ, 0 < c ∧ ∀ k l : ℕ, 1 ≤ l → 2*l ≤ k →
      ∃ N : ℕ, k ≤ N ∧ ∀ n : ℕ, N ≤ n →
        certifies (exactAnswer (n:=n) (k:=k) l) (c * Real.sqrt ((k:ℝ)/l)) := by sorry
