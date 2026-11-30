-- Prove2me | Theorems.hex_48.hex_02.Thm_RecoveryStorage3SUM_Variant_theorem_1_1_rat
-- name    : RecoveryStorage3SUM.Variant.theorem_1_1_rat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:11.024565+00:00
-- url     : https://prove2.me/theorems/4802be9a-90bf-4e4a-bc01-d746d9313606
-- title:
--   Theorem 1.1 for rational $\varepsilon$
-- statement:
--   Fix a rational $\varepsilon=a/c\in[0,1/2]$ (with $c>0$ and $2a\le c$), a polynomial bound $H(n+2)^\kappa$ on all integers, a multiplier $q\ge1$ and a failure exponent $d>0$. There are a word width $w=b(\lfloor\log_2(n+2)\rfloor+1)$, a randomized preprocessing program and a coin-free query program on the word RAM, and constants $C,e$, such that for every $n$ and all sets $A,B$ of $n$ integers bounded by $H(n+2)^\kappa$:
--
--   1. on every coin sequence, the preprocessing halts within $\lceil C(n+2)^2\log^e(n+2)\rceil$ steps and stores at most $C(n+2)^{2-\varepsilon}\log^e(n+2)$ bits;
--   2. except with probability $(n+2)^{-d}$ over the coins, every legal query $(A',B',C')$ with $A'\subseteq A$, $B'\subseteq B$ and $|C'|\le qn$ is answered correctly (for every target and for the 3SUM decision) within $\lceil C(n+2)^{3/2+\varepsilon}\log^e(n+2)\rceil$ steps.
--
--   This is the statement of Theorem 1.1 (p.2) restricted to rational $\varepsilon$, for which all construction parameters are integers computable by the machine.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, Theorem 1.1, p.2; §5, pp.13–14

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
/-- Theorem 1.1 for a rational tradeoff exponent `ε = a / c ∈ [0, 1/2]`. -/
theorem theorem_1_1_rat (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (H κ q : ℕ)
    (hH : 1 ≤ H) (hq : 1 ≤ q) (d : ℝ) (hd : 0 < d) :
    ∃ (b e : ℕ) (C : ℝ) (D : Oracle), 0 < b ∧ 0 < C ∧ CoinFree D.query ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
        D.PrepWithin (wordWidth b n) (prepInput as bs) (softSteps C 2 e n)
            (softBound C (2 - (a : ℝ) / c) e n) ∧
          coinLaw {ω : Coins | ¬ PreprocessingSucceeds D H κ q n (wordWidth b n)
              (softSteps C 2 e n) (softSteps C (3 / 2 + (a : ℝ) / c) e n) as bs ω} ≤
            ENNReal.ofReal (((n : ℝ) + 2) ^ (-d)) := by sorry

end RecoveryStorage3SUM.Variant
