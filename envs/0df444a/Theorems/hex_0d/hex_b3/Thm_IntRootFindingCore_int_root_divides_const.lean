-- Prove2me | Theorems.hex_0d.hex_b3.Thm_IntRootFindingCore_int_root_divides_const
-- name    : IntRootFindingCore.int_root_divides_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:52:13.431045+00:00
-- url     : https://prove2.me/theorems/0db3e54b-0b12-5fbe-a524-5db302001433
-- title:
--   Int root divides const: Theorem 2 (Universal Integer Root Constant-Term Divisibility):
-- statement:
--   Theorem 2 (Universal Integer Root Constant-Term Divisibility):
--       For EVERY integer polynomial a0 :: rest and EVERY integer root r with evalPoly (a0 :: rest) r = 0,
--       r divides a0 (i.e. exists k : Int, a0 = r * k)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntRootFindingCore.int_root_divides_const` from `lean/IntRootFindingCore.lean` (`ARR-2026-06KPNWVHZG9PVRQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean#L45-L54

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem IntRootFindingCore.int_root_divides_const (a0 : Int) (rest : List Int) (r : Int)
    (hroot : evalPoly (a0 :: rest) r = 0) :
    ∃ k : Int, a0 = r * k := by sorry
