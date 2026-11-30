-- Prove2me | Theorems.hex_03.hex_92.Thm_GaussianSynthesis_raw_dirty_update_defect
-- name    : GaussianSynthesis.raw_dirty_update_defect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.272597+00:00
-- url     : https://prove2.me/theorems/0392060d-32f3-4340-b096-967285436722
-- title:
--   GaussianScalarCircuits: Raw dirty update defect
-- statement:
--   Merely adding a valid fresh image to dirty centers leaves the old defect present; this identity guards against applying image-aware division too early.
--
--   Canonical Gaussian arithmetic, scalar circuit normalization and exact refinement lemmas.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianScalarCircuits.lean#L293-L299). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianScalarCircuits.lean#L293-L299 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
set_option autoImplicit true
open GaussianSynthesis

theorem GaussianSynthesis.raw_dirty_update_defect (oldD oldB : Int) (xs : List (Int × Int)) :
    mixedCenterN (oldB+(sumCenterColumns xs).sumB)
      (oldD+(sumCenterColumns xs).sumD)
      = mixedCenterN oldB oldD - 32*(sumCenterColumns xs).total := by sorry
