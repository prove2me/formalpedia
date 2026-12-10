-- Prove2me | Theorems.hex_04.hex_5e.Thm_Cycbp_bip_to_cl_compose
-- name    : Cycbp.bip_to_cl_compose
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:34.872238+00:00
-- url     : https://prove2.me/theorems/045e7105-6e44-5a66-9733-dd2144f45aba
-- title:
--   C$_k$ bootstrap: from Bip to Cl in two rounds at the hub level
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Composing the hub transition with Step K.** The Cycbp ladder passes from the bichromatic certificate $\mathrm{HoldsBip}\ k\ j\ i$ to a hub certificate when $2i+2=j$ (`Cycbp.stepP_hub`, proved), and from a hub certificate at level $g=j/2$ to the cluster certificate $\mathrm{HoldsCl}\ k\ j\ (g+1)$ (`Cycbp.stepK_cl`, proved).
--
--   This variation composes the two proved steps. At the hub level $2i+2=j$, with $2j+3\le k$:
--
--   $$\mathrm{HoldsBip}\ k\ j\ i\ \Longrightarrow\ \mathrm{HoldsCl}\ k\ j\ (i+2).$$
--
--   If true, the middle of the ladder collapses to a single two-round implication, shortening every later chain that passes through the hub. A disproof is a finite instance on $\mathrm{Fin}\ k$.
--
--   **Formalization Note.** `HoldsBip`, `HoldsHub`-free at the surface, and `HoldsCl` are those of `Definitions.Def_Cycbp_ChordP` (which imports the cluster definitions).
--
--   **Why this is a variation.** Why this is a variation. Both ingredients were proved in the December 2026 Cycbp wave; this poses their composition as the single reusable statement the ladder consumes at the hub level.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Composition of Cycbp.stepP_hub and Cycbp.stepK_cl (both Proved on Prove2Me, Dec 2026), Definitions.Def_Cycbp_ChordP. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Composition of Step P-to-hub (`Cycbp.stepP_hub`, Proved) with Step K
(`Cycbp.stepK_cl`, Proved): at the hub level `2 * i + 2 = j`, the bichromatic
certificate `Bip(i)` yields the cluster certificate `Cl(i + 2)` two rounds later. -/
theorem bip_to_cl_compose {k j i : ℕ} (hk5 : 5 ≤ k) (hi : 1 ≤ i) (h2 : 2 * i + 2 = j)
    (hjh : 2 * j + 1 ≤ k) (hY : 2 * j + 3 ≤ k) (H : HoldsBip k j i (by omega)) :
    HoldsCl k j (i + 2) (by omega) := by sorry

end Cycbp
