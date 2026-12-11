-- Prove2me | Theorems.hex_40.hex_7b.Thm_PrimeGap186_kloosterman2_correlation_bound
-- name    : PrimeGap186.kloosterman2_correlation_bound
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-11T11:00:10.629199+00:00
-- url     : https://prove2.me/theorems/407ba2c0-26f7-5e06-a775-067b76233ef1
-- title:
--   Rank-two Kloosterman correlation bound
-- statement:
--   For every prime $p$ and all nonzero $A,B \in \mathbb{F}_p$, $\|\sum_{t \neq 0,-1} \mathrm{Kl}_2(p,A/t)\,\mathrm{Kl}_2(p,B/(t+1))\| \le 8\,p\sqrt{p}$, where the sums use the unnormalized Kloosterman sum and the standard additive character. This is Proposition 2 (proof pp. 2-3, Lemma 4) of E. Fouvry, E. Kowalski and P. Michel, 'The Friedlander-Iwaniec character sum' (14 June 2013), p. 1; their $\mathrm{Kl}_2(c)$ is the unnormalized sum divided by $\sqrt{p}$ after $x \mapsto x^{-1}$, so their $8\sqrt{p}$ bound becomes exactly $8p\sqrt{p}$ here. Establishing this input unconditionally removes the second hypothesis.
-- source:
--   Fouvry, Kowalski, Michel, The Friedlander-Iwaniec character sum, Proposition 2 (p. 1, proof pp. 2-3, Lemma 4); https://people.math.ethz.ch/~kowalski/friedlander-iwaniec-sum.pdf

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman2_correlation_bound :
  ∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
    A ≠ 0 → B ≠ 0 →
      ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
        8 * (p : ℝ) * Real.sqrt (p : ℝ) := by sorry

end PrimeGap186
