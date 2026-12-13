-- Prove2me | Theorems.hex_24.hex_c0.Thm_EfficientQHT_theorem_53
-- name    : EfficientQHT.theorem_53
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:27:53.814666+00:00
-- url     : https://prove2.me/theorems/24c02184-4b83-5547-8513-d4323ff51658
-- title:
--   Theorem 53 · Classical query lower bound for product signs
-- statement:
--   In dimension $3k$, even for Boolean signs constant on unit cells, any finite randomized adaptive tester distinguishing the $1/8$-close and $1/4$-far cases for products of $k$ signs with success at least $2/3$ needs $\Omega(k)$ queries for large $k$. The fixed tolerances and dimension specify a worst-case family.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §5.3.1, Theorem 53

import Mathlib
import Definitions.hex_a4.hex_a0.Def_EfficientQHT_Applications
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT

theorem EfficientQHT.theorem_53 :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ (r : ℕ) (T : ClassicalTree (3*k) Bool),
        (∀ f : Point (3*k) → Bool, Measurable f → cells 0 f →
          tests (nearSigns k (1/8) (signed f)) (¬ nearSigns k (1/4) (signed f))
            (classicalProb T r (signed f) (fun b => b = true))) →
        c*k ≤ (r:ℝ) := by sorry
