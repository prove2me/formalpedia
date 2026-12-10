-- Prove2me | Theorems.hex_21.hex_37.Thm_Cycbp_stepE_iterate
-- name    : Cycbp.stepE_iterate
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:26:10.341149+00:00
-- url     : https://prove2.me/theorems/2137b0a4-eb13-5989-a324-04186094815d
-- title:
--   C$_k$ bootstrap: iterating the Step E (Cl) certificate
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Step E, iterated.** In the Cycbp series, the predicate $\mathrm{HoldsCl}\ k\ j\ i$ records that all cluster pairs of level $i$ are edges at round $i$ of the $C_k$-bootstrap process on the chorded cycle $J(k,j)$. The one-step theorem `Cycbp.stepE` (proved on the platform) advances the certificate from level $i$ to level $i+1$ when $j$ is even and $j+2i+3\le k$.
--
--   This variation iterates that step. For $5\le k$, even $j\ge 2$, $1\le i$, and every $t$ with $j+2(i+t)+3\le k$:
--
--   $$\mathrm{HoldsCl}\ k\ j\ i\ \Longrightarrow\ \mathrm{HoldsCl}\ k\ j\ (i+t).$$
--
--   If true, the cluster certificate persists across the whole admissible range of levels, giving the arc and finishing steps (`Cycbp.stepF`, `Cycbp.Arc_finish`) their hypothesis at the exact level they need. A disproof is a finite counterexample instance $(k,j,i,t)$ on $\mathrm{Fin}\ k$.
--
--   **Formalization Note.** `HoldsCl` is that of `Definitions.Def_Cycbp_ChordE`; the statement reuses the platform definitions unchanged.
--
--   **Why this is a variation.** Why this is a variation. `Cycbp.stepE` was proved in the December 2026 Cycbp wave; iterating it packages $t$ applications into the single statement the finishing steps consume.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on Cycbp.stepE (Proved on Prove2Me, Cycbp wave, Dec 2026), Definitions.Def_Cycbp_ChordE. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_a9.hex_aa.Def_Cycbp_ChordE

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Iteration of Step E (`Cycbp.stepE`, Proved): the cluster certificate
`Cl(i)` propagates to every level `i + t` that still fits below `k`. -/
theorem stepE_iterate {k j i t : Nat} (hk5 : 5 ≤ k) (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hi : 1 ≤ i) (ht : j + 2 * (i + t) + 3 ≤ k) (H : HoldsCl k j i (by omega)) :
    HoldsCl k j (i + t) (by omega) := by sorry

end Cycbp
