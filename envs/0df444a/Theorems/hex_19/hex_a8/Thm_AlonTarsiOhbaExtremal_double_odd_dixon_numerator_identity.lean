-- Prove2me | Theorems.hex_19.hex_a8.Thm_AlonTarsiOhbaExtremal_double_odd_dixon_numerator_identity
-- name    : AlonTarsiOhbaExtremal.double_odd_dixon_numerator_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:45:36.288161+00:00
-- url     : https://prove2.me/theorems/19a89625-2949-536f-947b-2722bcff28a8
-- title:
--   Double odd dixon numerator identity: Exact algebraic heart of the Double-Odd-Edge Dixon Identity (0 Classical.choice!):
-- statement:
--   Exact algebraic heart of the Double-Odd-Edge Dixon Identity (0 Classical.choice!):
--       `(2a+1)(b+c+1) + (2b+1)(a+c+1) - (2c+1)(a+b+1) = (2a+1)(2b+1)` for ALL `a, b, c : Int`.
--       Every `c`-term cancels identically, proving `2 T_{+-} / I(A,B,C) = (A+B)/(2(A+B+C))`
--       and hence `T_{++} = (A+B+2C)/(4(A+B+C)) * I(A,B,C) > 0` for all `A, B >= 1, C >= 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.double_odd_dixon_numerator_identity` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L669-L697

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.double_odd_dixon_numerator_identity (a b c : Int) :
    (2 * a + 1) * (b + c + 1) + (2 * b + 1) * (a + c + 1) - (2 * c + 1) * (a + b + 1) =
    (2 * a + 1) * (2 * b + 1) := by sorry
