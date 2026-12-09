-- Prove2me | Theorems.hex_36.hex_01.Thm_OpenAISunflowersSharpExt_lemma82_exact_parity_split_sharp_thresholds
-- name    : OpenAISunflowersSharpExt.lemma82_exact_parity_split_sharp_thresholds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:00:10.275986+00:00
-- url     : https://prove2.me/theorems/36011b14-b3f5-5636-8e06-39cf24731e45
-- title:
--   Lemma82 exact parity split sharp thresholds: Exact parity-split sharp integer tail-threshold theorem for ALL `n >= 1` (Theorem 4.1(i)-(iii)):
-- statement:
--   Exact parity-split sharp integer tail-threshold theorem for ALL `n >= 1` (Theorem 4.1(i)-(iii)):
--       Let `k = floor(n/2) >= 0`, `a0 = k + 1`, and canonical `d = q + 1` where `m - 1 = q*(k + 1) + r0`,
--       `0 <= r0 < k + 1`.
--       1. Even `n = 2*k` (`k >= 1`): all three conditions hold for EVERY `m >= k^2 + 1 = n^2/4 + 1`,
--          and loser fails strictly at `m = k^2`;
--       2. Odd `n = 2*k + 1` (`k >= 0`, including `n = 1`): all three conditions hold for EVERY
--          `m >= 2*k^2 + 2*k + 2 = (n^2 + 3)/2`, and unanimous fails strictly at `m = 2*k^2 + 2*k + 1`;
--       3. Unconditional absolute minimum over ALL `d' >= 1` WITH explicit attainment witnesses:
--          - Even `n = 2*k` (`k >= 1`): `m' >= k + 1`, attained at `(m' = k + 1, d' = 1)` satisfying
--            winner, loser, and unanimous (`2*k * 1 <= 2*k`);
--          - Odd `n = 2*k + 1` (`k >= 0`): `m' >= 2*k + 2`, attained at `(m' = 2*k + 2, d' = 2)`
--            satisfying winner, loser, and unanimous (`(2*k + 1) * 2 <= 2*(2*k + 1)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OpenAISunflowersSharpExt.lemma82_exact_parity_split_sharp_thresholds` from `lean/OpenAISunflowersSharpExt.lean` (`ARR-2026-7Z5VMWEW9M92PT7F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Optimal 2D-Strip and Confocal-Ellipse Planar Sunflower Geometry (O(r^5) -> O(r^(8/3) log r) with Omega(r^(8/3)) Dyadic-Shell Barrier), Equality-Filter Trade-Off", AIRR.SCIENCE record ARR-2026-7Z5VMWEW9M92PT7F, https://airr.science/papers/ARR-2026-7Z5VMWEW9M92PT7F/ (DOI: 10.5281/zenodo.24731862) â€” lean/OpenAISunflowersSharpExt.lean#L538-L688

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem OpenAISunflowersSharpExt.lemma82_exact_parity_split_sharp_thresholds
    (k m q r0 ty tx : Int) (hk : 0 ≤ k)
    (hr0_lo : 0 ≤ r0) (hr0_hi : r0 < k + 1)
    (hdiv : m - 1 = q * (k + 1) + r0)
    (hty : k + 1 ≤ ty) (htx : tx ≤ k) :
    let a0 := k + 1
    let d := q + 1
    -- Part 1: Even n = 2*k (k >= 1) exact tail threshold m >= k^2 + 1 + failure at m = k^2
    (1 ≤ k →
      (k * k + 1 ≤ m →
          m - 1 < ty * d ∧ tx * d ≤ m - 1 ∧ 1 ≤ 2 * (m - 1) - (2 * k) * d + 1) ∧
      (m = k * k → m - 1 < k * d)) ∧
    -- Part 2: Odd n = 2*k + 1 (k >= 0) exact tail threshold m >= 2*k^2 + 2*k + 2 + failure at m = 2*k^2 + 2*k + 1
    ((2 * (k * k) + 2 * k + 2 ≤ m →
        m - 1 < ty * d ∧ tx * d ≤ m - 1 ∧ 1 ≤ 2 * (m - 1) - (2 * k + 1) * d + 1) ∧
     (m = 2 * (k * k) + 2 * k + 1 → 2 * (m - 1) < (2 * k + 1) * d)) ∧
    -- Part 3: Unconditional absolute minimum over ALL d' >= 1 + explicit attainment witnesses
    ((1 ≤ k →
        (∀ d' m' : Int, 1 ≤ d' → k * d' ≤ m' - 1 → k + 1 ≤ m') ∧
        ((k + 1) - 1 < a0 * 1 ∧ k * 1 ≤ (k + 1) - 1 ∧ 1 ≤ 2 * ((k + 1) - 1) - (2 * k) * 1 + 1)) ∧
     ((∀ d' m' : Int, 1 ≤ d' → m' ≤ a0 * d' → (2 * k + 1) * d' ≤ 2 * (m' - 1) → 2 * k + 2 ≤ m') ∧
      ((2 * k + 2) - 1 < a0 * 2 ∧ k * 2 ≤ (2 * k + 2) - 1 ∧ 1 ≤ 2 * ((2 * k + 2) - 1) - (2 * k + 1) * 2 + 1))) := by sorry
