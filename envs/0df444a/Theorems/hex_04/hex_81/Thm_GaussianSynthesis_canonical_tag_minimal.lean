-- Prove2me | Theorems.hex_04.hex_81.Thm_GaussianSynthesis_canonical_tag_minimal
-- name    : GaussianSynthesis.canonical_tag_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.272597+00:00
-- url     : https://prove2.me/theorems/0481b733-cfc7-4e1e-a723-f18b0e098fa6
-- title:
--   GaussianScalarCircuits: Canonical tag minimal
-- statement:
--   A canonical pi tag is the least possible nonnegative tag among all exact Gaussian numerator representations of the same value.
--
--   Canonical Gaussian arithmetic, scalar circuit normalization and exact refinement lemmas.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianScalarCircuits.lean#L641-L647). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/GaussianScalarCircuits.lean#L641-L647 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
set_option autoImplicit true
open GaussianSynthesis
open GaussianParity

theorem GaussianSynthesis.canonical_tag_minimal {x y : Fraction}
    (hx : Canonical x) (hxy : SameValue x y) : x.exponent ≤ y.exponent := by sorry
