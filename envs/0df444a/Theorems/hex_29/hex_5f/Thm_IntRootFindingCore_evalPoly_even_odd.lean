-- Prove2me | Theorems.hex_29.hex_5f.Thm_IntRootFindingCore_evalPoly_even_odd
-- name    : IntRootFindingCore.evalPoly_even_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:52:23.959425+00:00
-- url     : https://prove2.me/theorems/295ff386-fdd2-517c-a738-b342e82a8f92
-- title:
--   Eval Poly even odd: Helper: universal even-odd decomposition P(x) = P_even(x^2) + x * P_odd(x^2)
-- statement:
--   Helper: universal even-odd decomposition P(x) = P_even(x^2) + x * P_odd(x^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntRootFindingCore.evalPoly_even_odd` from `lean/IntRootFindingCore.lean` (`ARR-2026-06KPNWVHZG9PVRQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean#L69-L99

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem IntRootFindingCore.evalPoly_even_odd (p : List Int) (x : Int) :
    evalPoly p x = evalPoly (polyEven p) (x * x) + x * evalPoly (polyOdd p) (x * x) := by sorry
