-- Prove2me | Theorems.hex_3d.hex_de.Thm_PluralismPairwise_Main_proposition_B_2
-- name    : PluralismPairwise.Main.proposition_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:21.627491+00:00
-- url     : https://prove2.me/theorems/3dde58fa-968d-5c9f-a555-bc615c44b56d
-- title:
--   Proposition B.2 — equal treatment can be perfectly inseparable (corrected: nondegenerate queries)
-- statement:
--   In the proof's two-input counterpart instance, the two counterpart-consistent rules have utility $1$, the other two rules have utility $0$, and equal treatment is perfectly inseparable with margin $1$ at every distinct-output query.
--
--   Differences from the source:
--   - correction: the source includes degenerate queries → Lean requires distinct outputs; reason: a positive perfect-inseparability gap is impossible when the outputs coincide
--   - generalization: the source states an existential instance → Lean states the proof's concrete instance and all displayed values; reason: the concrete witness implies the existential
--   - encoding: the source uses labels $a,a',b$ and an explicit counterpart bijection → Lean uses the same binary label at the two inputs; reason: label $0$ means $a$ or $a'$ at its input and label $1$ means $b$, exactly encoding the counterpart map
-- source:
--   arXiv:2607.02672v2, Proposition B.2, pp. 43--44 (PDF 44--45)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Proposition B.2, pp. 43--44 (PDF 44--45), with the
counterpart map encoded by the common binary label. -/
theorem proposition_B_2 :
    equalTreatment2 Faa = 1 ∧ equalTreatment2 Fbb = 1 ∧
    equalTreatment2 Fab = 0 ∧ equalTreatment2 Fba = 0 ∧
    PerfectlyInseparablePriority (onePriorityModel equalTreatment2) 0 := by sorry

end PluralismPairwise.Main
