-- Prove2me | Theorems.hex_19.hex_19.Thm_Kyprianou_Ch06_Bridges_priorConfigComposeMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.priorConfigComposeMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:16:38.10673+00:00
-- url     : https://prove2.me/theorems/19190b9b-5b53-516c-9176-44092e4c9bee
-- title:
--   Prior configuration composition is measurable
-- statement:
--   If the excursion configuration is measurable, the prior restricted configuration is measurable, by composing the proved prior restrict map with config. Isolates prior composition for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small composition step using proved 290d7ffb; tail factorization and final assembly remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_29.hex_0d.Thm_Kyprianou_Ch06_Bridges_priorRestrictMapMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorConfigComposeMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
