-- Prove2me | Theorems.hex_26.hex_8d.Thm_ImmanantHermiteWronskian_thm04_frobenius_alpha_pos
-- name    : ImmanantHermiteWronskian.thm04_frobenius_alpha_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:29:26.876153+00:00
-- url     : https://prove2.me/theorems/268d1483-d0a6-5c02-aadd-f86ee8c88db8
-- title:
--   Thm04 frobenius alpha pos: `alpha(d, r)` has strictly positive numerator for every `d` and `r`
-- statement:
--   `alpha(d, r)` has strictly positive numerator for every `d` and `r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm04_frobenius_alpha_pos` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L89-L97

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm04_frobenius_alpha_pos (d r : Nat) : 0 < (frobAlpha d r).num := by sorry
