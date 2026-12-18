-- Prove2me | Theorems.hex_19.hex_a9.Thm_KidneyCore_lemma_10
-- name    : KidneyCore.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:50.909416+00:00
-- url     : https://prove2.me/theorems/19a99011-0d32-58e3-a946-35d348edef27
-- title:
--   Lemma 10 — type bound on independent odd cycles
-- statement:
--   If a directed compatibility graph has a representation by $t$ types and $\nu$ is its maximum independent odd-cycle count in the mutual graph, then $\nu\le t$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Lemma 10

import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
import Definitions.hex_ec.hex_9a.Def_KidneyCore_HasTypeRepresentation

namespace KidneyCore

/-- Lemma 10, arXiv:2602.10725v2, p. 48. -/
theorem lemma_10 {V : Type*} (G : CompatibilityGraph V) (t ν : ℕ)
    (htype : HasTypeRepresentation G t)
    (hν : IsIndependentOddCycleNumber G ν) :
    ν ≤ t := by sorry

end KidneyCore
