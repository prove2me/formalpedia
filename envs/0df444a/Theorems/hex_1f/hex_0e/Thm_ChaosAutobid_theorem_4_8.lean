-- Prove2me | Theorems.hex_1f.hex_0e.Thm_ChaosAutobid_theorem_4_8
-- name    : ChaosAutobid.theorem_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:33.728712+00:00
-- url     : https://prove2.me/theorems/1f0e612b-9720-5af2-a408-4756edaf64b6
-- title:
--   Theorem 4.8 (corrected: closed interval) — gradient descent (8) for a single autobidder with reserve prices is conjugate to the logistic map
-- statement:
--   **Theorem 4.8** (autobidding dynamics subsume the logistic map; corrected interval). The instance with a single autobidder and a continuum of unit-value items with reserve-price density $1$ on $[0,\infty)$ has utility $u(m) = m - m^2/2$ for $m \ge 0$. For every $r \in (1, 4]$, with learning rate $\eta = r - 1$ the map of the dynamics (8), $F(m) = \max\{0, m + \eta u(m)\}$, maps $[0, 2r/(r-1)]$ into itself, and the rescaled multiplier $x = \varphi(m) = (r-1)m/(2r)$ follows the logistic map there: $\varphi(F(m)) = r\,\varphi(m)(1 - \varphi(m))$ for every $m \in [0, 2r/(r-1)]$.
--
--   Differences from the source:
--   - correction: the regime m ∈ (0, 2r/(r − 1)) with r ≤ 4, claimed invariant on p. 20 → the closed interval [0, 2r/(r − 1)] (x ∈ [0, 1]); reason: the open interval is not invariant at r = 4: m = 4/3 (x = 1/2) maps to 8/3 = 2r/(r − 1) (x = 1); on the closed interval the conjugacy holds for every r ∈ (1, 4]. Excluded cases: none (the closed interval contains the open one)
--   - reading: 'there is an instance with a single autobidder and reserve prices such that (8) recovers the logistic map' → the explicit instance (density 1 on [0, ∞)), every r ∈ (1, 4] with η = r − 1, u(m) = m − m²/2, invariance and the conjugacy φ(F(m)) = r φ(m)(1 − φ(m)); reason: the construction on p. 20 (eq. (10)); r > 1 makes η > 0, and r ≤ 4 is the paper's range
--   - encoding: the logistic map in the rescaled multiplier x = (r − 1)m/(2r) → φ(m) = (r − 1)m/(2r) and `logistic r x = r x (1 − x)`; reason: the same conjugacy
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Theorem 4.8, p. 21 (PDF 23); construction p. 20 (PDF 22)

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete

namespace ChaosAutobid

/-- **Theorem 4.8** (autobidding dynamics subsume the logistic map) (arXiv:2602.09118v1, p. 21,
PDF 23; construction p. 20, PDF 22): the instance with a single autobidder and a continuum of unit
value items with reserve-price density `1` on `[0, ∞)` has utility `u(m) = m − m²/2` for `m ≥ 0`.
For every `r ∈ (1, 4]`, with learning rate `η = r − 1` the map of the dynamics (8),
`F(m) = max{0, m + η u(m)}`, maps `[0, 2r/(r − 1)]` into itself, and the rescaled multiplier
`x = φ(m) = (r − 1) m / (2r)` follows the logistic map there: `φ(F(m)) = r φ(m) (1 − φ(m))`.

**Formalization Note** The proof's interval `(0, 2r/(r − 1))` is not invariant at `r = 4`
(`m = 4/3` maps to the endpoint `8/3`); the closed interval `[0, 2r/(r − 1)]`, i.e. `x ∈ [0, 1]`, is
used. -/
theorem theorem_4_8 (r : ℝ) (hr1 : 1 < r) (hr4 : r ≤ 4) :
    (∀ m : ℝ, 0 ≤ m → unitDensitySystem.utility (fun _ => m) 0 = m - m ^ 2 / 2) ∧
    Set.MapsTo (fun m => unitDensitySystem.gradientStep (r - 1) (fun _ => m) 0)
      (Set.Icc 0 (2 * r / (r - 1))) (Set.Icc 0 (2 * r / (r - 1))) ∧
    ∀ m ∈ Set.Icc 0 (2 * r / (r - 1)),
      (r - 1) * unitDensitySystem.gradientStep (r - 1) (fun _ => m) 0 / (2 * r) =
        logistic r ((r - 1) * m / (2 * r)) := by sorry

end ChaosAutobid
