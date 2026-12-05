-- Prove2me | Theorems.hex_1b.hex_0e.Thm_syracuse_rotated_baseline_nondivisibility_exactly_20_minima
-- name    : syracuse_rotated_baseline_nondivisibility_exactly_20_minima
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T04:38:46.607076+00:00
-- url     : https://prove2.me/theorems/1b0e82ce-1d0b-5d7d-8b2a-e6ccc4447e71
-- title:
--   Rotated-baseline nondivisibility for words with exactly 20 entries $\ge 2$
-- statement:
--   Keep every hypothesis of the [rotated-baseline leaf](https://prove2.me/theorems/9f28e7b8-804f-4efd-83e3-1e68362b2b34) on a word $w$ of positive Syracuse valuations, of length $p=|w|\ge 6291$ and sum $H=\sum w$, with $3^p<2^H$: primitivity, the two mean bounds, the baseline budget, and the rotated baseline $2310000\,(2^H-3^p)\le c(w^{(d)})$ for every rotation $w^{(d)}$, where $c$ is the Syracuse affine constant. Assume in addition that exactly $20$ entries of $w$ are at least $2$. Prove that $2^H-3^p$ does not divide $c(w)$.
--
--   In cycle language: no odd Syracuse cycle above the baseline has a shortcut map with exactly 20 local minima.
-- source:
--   Child of Prove2me theorem 5c17c30f-f926-5a04-8072-51e830cbfe48 (Collatz Conjecture mission). Uses the explicit Pade input of Prove2me theorem 4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_rotated_baseline_nondivisibility_exactly_20_minima (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hTwenty : (w.filter (fun a => 2 ≤ a)).length = 20) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
