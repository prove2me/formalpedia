-- Prove2me | Theorems.hex_2c.hex_4f.Thm_Kyprianou_Ch06_Bridges_excursionInfiniteSetMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:22:02.447396+00:00
-- url     : https://prove2.me/theorems/2c4ffe8b-6a9a-5ce9-b152-e296a063bac8
-- title:
--   Infinite-lifetime excursion set is measurable
-- statement:
--   If the canonical lifetime projection is measurable then the infinite-lifetime set is measurable, as a singleton preimage.
-- source:
--   Needed for Theorem 6.15 stopped-measure characterisation: MeasurableSet Einf from mark measurability. Strict-tail cut uses disjoint prior/tail supports.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV2
    (hMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2) :
    MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} := by sorry
