-- Prove2me | Theorems.hex_1f.hex_27.Thm_EfficientQHT_lemma_52
-- name    : EfficientQHT.lemma_52
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:27:27.987175+00:00
-- url     : https://prove2.me/theorems/1f27c841-56b3-5464-ad21-6f444752f1b1
-- title:
--   Lemma 52 · Tolerant testing of product signs
-- statement:
--   For bounded fixed-point functions, one circuit with $O((b-a)^{-2})$ value queries distinguishes correlation at least $1-a$ with some member of the family of product signs supported on exactly $k$ coordinates from correlation strictly below $1-b$ with every such member. Success is at least $2/3$. The query returns the signed value, so the test can distinguish opposite correlations.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §5.3, Lemma 52

import Mathlib
import Definitions.hex_a4.hex_a0.Def_EfficientQHT_Applications
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT

theorem EfficientQHT.lemma_52:
    ∃ C : ℝ, 0 < C ∧ ∀ n P R k : ℕ, 0 < n → k ≤ n →
      ∀ a b : ℝ, 0 < a → a < b → b < 1 →
        ∃ (q m : ℕ) (U : Experiment (n*q+(R+2)) m) (flag : Fin m),
          0 < q ∧ (U.queryCount 0:ℝ) ≤ C/(b-a)^2 ∧
          ∀ f : Point n → ℝ, fixedInput P R f →
            tests (nearSigns k a f) (¬ nearSigns k b f)
              (eventProb (born U (valueQuery q R f)) (fun y => y flag = true)) := by sorry
