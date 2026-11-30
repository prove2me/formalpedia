-- Prove2me | Theorems.hex_1d.hex_92.Thm_RecoveryStorage3SUM_Variant_theorem_1_1_of_rat
-- name    : RecoveryStorage3SUM.Variant.theorem_1_1_of_rat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:34:11.943552+00:00
-- url     : https://prove2.me/theorems/1d92e273-5dea-4824-a425-e4965afd0f08
-- title:
--   Theorem 1.1 for every rational $\varepsilon\in[0,1/2]$
-- statement:
--   Theorem 1.1 of Carmel–Kosoburd–Krauthgamer, in the exact form of the mission goal, for every **rational** tradeoff exponent.
--
--   Let $\varepsilon\in[0,1/2]$ be a rational number. Fix a polynomial bound $H(n+2)^\kappa$ on all input integers, a multiplier $q'\ge1$ with $|C'|\le q'n$, and a failure exponent $d>0$. Then there are a word width $b\lfloor\log_2(n+2)\rfloor+O(b)$, a preprocessing program and a coin-free query program, with constants, such that on every legal input $(A,B)$ of size $n$:
--
--   1. on every coin sequence the preprocessing halts within $\widetilde O(n^2)$ steps and stores $\widetilde O(n^{2-\varepsilon})$ bits;
--   2. except with probability at most $(n+2)^{-d}$ over the coins, every legal query is answered correctly within $\widetilde O(n^{3/2+\varepsilon})$ steps.
--
--   This is the mission goal `RecoveryStorage3SUM.Adaptive.theorem_1_1` with the extra hypothesis that $\varepsilon$ is rational. The goal itself quantifies over all real $\varepsilon$.
--
--   **Formalization Note** The hypothesis is written $\varepsilon=q$ for some $q\in\mathbb Q$. The parameter `q'` is the target-set multiplier `q` of the goal, renamed to avoid a clash.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, Theorem 1.1, p.2

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
/-- Theorem 1.1 in the exact form of the mission goal, for every rational `ε ∈ [0, 1/2]`. -/
theorem theorem_1_1_of_rat (ε : ℝ) (q : ℚ) (hεq : ε = q) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (H κ q' : ℕ) (hH : 1 ≤ H) (hq : 1 ≤ q') (d : ℝ) (hd : 0 < d) :
    ∃ (b e : ℕ) (C : ℝ) (D : Oracle), 0 < b ∧ 0 < C ∧ CoinFree D.query ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
        D.PrepWithin (wordWidth b n) (prepInput as bs) (softSteps C 2 e n)
            (softBound C (2 - ε) e n) ∧
          coinLaw {ω : Coins | ¬ PreprocessingSucceeds D H κ q' n (wordWidth b n)
              (softSteps C 2 e n) (softSteps C (3 / 2 + ε) e n) as bs ω} ≤
            ENNReal.ofReal (((n : ℝ) + 2) ^ (-d)) := by sorry

end RecoveryStorage3SUM.Variant
