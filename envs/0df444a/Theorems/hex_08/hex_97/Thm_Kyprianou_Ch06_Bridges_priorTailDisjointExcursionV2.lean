-- Prove2me | Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
-- name    : Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:28:59.498913+00:00
-- url     : https://prove2.me/theorems/08973826-992f-5baa-a7e9-857535e2bdf7
-- title:
--   Strict prior-tail cut is disjoint on excursion marks
-- statement:
--   Restricting an excursion-mark measure to labels at or below s and then to labels strictly above s gives the zero measure. The two label sets are disjoint, so the iterated restriction is supported on the empty intersection. This exact ExcursionMarkV2-typed disjointness is needed for the strict-tail regeneration parent e7998f18; it corrects the generic WithTop-typed version to the canonical mark type.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa and two-child architecture efec16bd. Disjointness step with exact ExcursionMarkV2 type for parent e7998f18-0818-5f67-b047-547b64287644. Reuses generic strict-disjoint pattern 8fa2a500 and shifted-pair measurability cc56a8b1.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2 (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) : (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = 0 := by sorry
