-- Prove2me | Theorems.hex_0f.hex_a9.Thm_Kyprianou_Ch06_Bridges_tailRemainingLifeCompMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingLifeCompMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:15:14.804006+00:00
-- url     : https://prove2.me/theorems/0fa93268-82c3-5a7e-a88e-b16b31e9a318
-- title:
--   Tail remaining life composition is measurable
-- statement:
--   If total life is measurable, the remaining-life map sending life to infinity or total-minus-s is measurable, by composing the proved tail-life map with life. Isolates tail-life measurability composition for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small composition step using proved e5a440f6; prior/tail factorization and final assembly remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e5.hex_a4.Thm_Kyprianou_Ch06_Bridges_tailRemainingLifeMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRemainingLifeCompMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (s : NNReal) :
    Measurable (fun w : Omega => if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) := by sorry
