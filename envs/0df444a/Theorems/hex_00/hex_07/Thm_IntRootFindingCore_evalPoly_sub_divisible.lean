-- Prove2me | Theorems.hex_00.hex_07.Thm_IntRootFindingCore_evalPoly_sub_divisible
-- name    : IntRootFindingCore.evalPoly_sub_divisible
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:52:02.204349+00:00
-- url     : https://prove2.me/theorems/0007ba4e-a39e-5e24-8f79-fc45a831bf46
-- title:
--   Eval Poly sub divisible: Theorem 1 (Universal Factor / Difference Divisibility Theorem over Z):
-- statement:
--   Theorem 1 (Universal Factor / Difference Divisibility Theorem over Z):
--       For EVERY integer polynomial p : List Int of arbitrary degree and ALL x, y : Int:
--         (x - y) | (evalPoly p x - evalPoly p y)!
--       In particular, if evalPoly p r = 0, then (x - r) | evalPoly p x for every x : Int!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntRootFindingCore.evalPoly_sub_divisible` from `lean/IntRootFindingCore.lean` (`ARR-2026-06KPNWVHZG9PVRQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean#L18-L43

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem IntRootFindingCore.evalPoly_sub_divisible (p : List Int) (x y : Int) :
    ∃ q : Int, evalPoly p x - evalPoly p y = (x - y) * q := by sorry
