-- Prove2me | Theorems.hex_37.hex_06.Thm_OpenAISunflowersSharpExt_lemma82_majority_winner_200x_sharp_threshold
-- name    : OpenAISunflowersSharpExt.lemma82_majority_winner_200x_sharp_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:58:40.862711+00:00
-- url     : https://prove2.me/theorems/3706e9dd-108a-51c8-b1f2-d32bf4bd9139
-- title:
--   Lemma82 majority winner 200x sharp threshold: Uniform quadratic sufficient threshold `m >= 2 * a0^2` (`a0 = floor(n/2) + 1`) for the
-- statement:
--   Uniform quadratic sufficient threshold `m >= 2 * a0^2` (`a0 = floor(n/2) + 1`) for the
--       three majority-differentiation inequalities (winner, loser, unanimous) with canonical
--       step `d = floor((m - 1) / a0) + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OpenAISunflowersSharpExt.lemma82_majority_winner_200x_sharp_threshold` from `lean/OpenAISunflowersSharpExt.lean` (`ARR-2026-7Z5VMWEW9M92PT7F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Optimal 2D-Strip and Confocal-Ellipse Planar Sunflower Geometry (O(r^5) -> O(r^(8/3) log r) with Omega(r^(8/3)) Dyadic-Shell Barrier), Equality-Filter Trade-Off", AIRR.SCIENCE record ARR-2026-7Z5VMWEW9M92PT7F, https://airr.science/papers/ARR-2026-7Z5VMWEW9M92PT7F/ (DOI: 10.5281/zenodo.24731862) â€” lean/OpenAISunflowersSharpExt.lean#L490-L532

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem OpenAISunflowersSharpExt.lemma82_majority_winner_200x_sharp_threshold
    (n m q r0 ty tx : Int)
    (hn : 1 ≤ n) (a0 : Int) (ha0_lo : n + 1 ≤ 2 * a0) (ha0_hi : 2 * a0 ≤ n + 2)
    (hm_ge : 2 * (a0 * a0) ≤ m)
    (hr0_lo : 0 ≤ r0) (hr0_hi : r0 < a0)
    (hdiv : m - 1 = q * a0 + r0)
    (hty : a0 ≤ ty) (htx : tx ≤ a0 - 1) :
    let d := q + 1
    (m - 1 < ty * d) ∧
    (tx * d ≤ m - 1) ∧
    (1 ≤ 2 * (m - 1) - n * d + 1) := by sorry
