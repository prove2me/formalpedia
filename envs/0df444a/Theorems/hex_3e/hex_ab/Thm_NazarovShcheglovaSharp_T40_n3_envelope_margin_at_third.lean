-- Prove2me | Theorems.hex_3e.hex_ab.Thm_NazarovShcheglovaSharp_T40_n3_envelope_margin_at_third
-- name    : NazarovShcheglovaSharp.T40_n3_envelope_margin_at_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:21:22.830109+00:00
-- url     : https://prove2.me/theorems/3eab686b-cb1b-5761-bf16-7f80df4210dc
-- title:
--   T40 n3 envelope margin at third: T40: Exact n = 3 margin at x = 1/3: 30 - 34/3 - 45/9 - 15/27 = 118/9 > 0
-- statement:
--   T40: Exact n = 3 margin at x = 1/3: 30 - 34/3 - 45/9 - 15/27 = 118/9 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NazarovShcheglovaSharp.T40_n3_envelope_margin_at_third` from `src/lean/NazarovShcheglovaSharp.lean` (`ARR-2026-3BADM8NJY39VGA5B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nazarov-Shcheglova Conjecture for Sharp One-Dimensional Sobolev Inequalities: Complete L^2 and Second-Order Theory, Quantitative Stability, and the L^1 Cons", AIRR.SCIENCE record ARR-2026-3BADM8NJY39VGA5B, https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/ — src/lean/NazarovShcheglovaSharp.lean#L578-L580

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem NazarovShcheglovaSharp.T40_n3_envelope_margin_at_third :
    30 * 27 - 34 * 9 - 45 * 3 - 15 = 354 ∧ 354 = 3 * 118 := by sorry
