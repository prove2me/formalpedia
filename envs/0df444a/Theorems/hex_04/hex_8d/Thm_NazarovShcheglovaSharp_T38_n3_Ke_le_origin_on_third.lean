-- Prove2me | Theorems.hex_04.hex_8d.Thm_NazarovShcheglovaSharp_T38_n3_Ke_le_origin_on_third
-- name    : NazarovShcheglovaSharp.T38_n3_Ke_le_origin_on_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:23:17.104133+00:00
-- url     : https://prove2.me/theorems/048d96d7-6b91-5bc2-adb0-082afb6e8d6d
-- title:
--   T38 n3 Ke le origin on third: T38: Complete constructive proof that 1/96 - K_even^{(3)}(x, x) >= 0 on [0, 1/3]:
-- statement:
--   T38: Complete constructive proof that 1/96 - K_even^{(3)}(x, x) >= 0 on [0, 1/3]:
--       (34D^2 - 128Dx + 138x^2)D^4 + (2D^4 - 60x^4)D^2 + 15x^6 >= 0 for 0 <= 3x <= D!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NazarovShcheglovaSharp.T38_n3_Ke_le_origin_on_third` from `src/lean/NazarovShcheglovaSharp.lean` (`ARR-2026-3BADM8NJY39VGA5B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nazarov-Shcheglova Conjecture for Sharp One-Dimensional Sobolev Inequalities: Complete L^2 and Second-Order Theory, Quantitative Stability, and the L^1 Cons", AIRR.SCIENCE record ARR-2026-3BADM8NJY39VGA5B, https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/ — src/lean/NazarovShcheglovaSharp.lean#L529-L546

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem NazarovShcheglovaSharp.T38_n3_Ke_le_origin_on_third (x D : Int) (hx : 0 ≤ x) (hD : 0 < D) (h3x : 3 * x ≤ D) :
    0 ≤ (34 * (D * D) - 128 * (D * x) + 138 * (x * x)) * ((D * D) * (D * D)) +
        (2 * ((D * D) * (D * D)) - 60 * ((x * x) * (x * x))) * (D * D) +
        15 * (((x * x) * (x * x)) * (x * x)) := by sorry
