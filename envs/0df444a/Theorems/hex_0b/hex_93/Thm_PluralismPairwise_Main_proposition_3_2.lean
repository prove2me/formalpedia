-- Prove2me | Theorems.hex_0b.hex_93.Thm_PluralismPairwise_Main_proposition_3_2
-- name    : PluralismPairwise.Main.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:11.259346+00:00
-- url     : https://prove2.me/theorems/0b935bb4-e9dd-5fed-a7e3-a3824c121403
-- title:
--   Proposition 3.2 — egalitarianism can be perfectly inseparable (corrected: nondegenerate queries)
-- statement:
--   In the proof's two-recipient, two-good, uniform instance, the two split rules have egalitarian utility $1$, the two constant rules have utility $0$, and the egalitarian priority is perfectly inseparable with margin $1$ at every distinct-output query.
--
--   Differences from the source:
--   - correction: the source says all local pairwise queries → Lean's priority-level notion excludes $y=y'$; reason: perfect inseparability with positive margin is impossible on an equal-output query
--   - generalization: the source states existence of some task → Lean gives the proof's explicit task, all four utility values, and the perfect-inseparability witness; reason: this explicit witness implies the source existential
-- source:
--   arXiv:2607.02672v2, Proposition 3.2, pp. 15--16 (PDF 16--17)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Proposition 3.2, pp. 15--16 (PDF 16--17), in the
proof's explicit two-recipient, two-good instance. -/
theorem proposition_3_2 :
    egalitarian2 Fab = 1 ∧ egalitarian2 Fba = 1 ∧
    egalitarian2 Faa = 0 ∧ egalitarian2 Fbb = 0 ∧
    PerfectlyInseparablePriority (onePriorityModel egalitarian2) 0 := by sorry

end PluralismPairwise.Main
