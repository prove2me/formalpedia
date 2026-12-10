-- Prove2me | Theorems.hex_38.hex_58.Thm_Cycbp_JJ_top_half_even
-- name    : Cycbp.JJ_top_half_even
-- status  : Open
-- author  : @Secousses
-- created : 2026-12-10T07:26:09.899071+00:00
-- url     : https://prove2.me/theorems/38582ff1-92cb-56f5-bb19-fcaf5b52dc18
-- title:
--   C$_k$ bootstrap on $J(k,j)$, even $k$: completion by round $k/2$ for an even chord
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **The even case of the half-round completion.** Let $J(k,j)$ be the cycle $0,1,\dots,k-1,0$ on $\mathrm{Fin}\ k$ together with the chord $0$--$j$, and let $\mathrm{proc}\ k\ G\ i$ be the graph obtained after $i$ rounds of the $C_k$-bootstrap process (in each round, add every pair joined by a simple path on $k$ vertices). For odd $k$, the proved theorem `Cycbp.JJ_top_half` says the process on $J(k,j)$ reaches the complete graph $\top$ by round $(k-1)/2$ whenever $2\le j$ and $j+2\le k$.
--
--   This variation poses the even analogue. For even $k\ge 6$ and an even chord position $j$ with $2\le j$ and $j+2\le k$:
--
--   $$\mathrm{proc}\ k\ (J(k,j))\ (k/2)=\top.$$
--
--   Small cases support the statement: exhaustive computation for $k=6$ (chords $j=2,4$) and $k=8$ (chords $j=2,4,6$) shows completion exactly at round $k/2$. A disproof would be a single even pair $(k,j)$ where round $k/2$ is not yet complete — a finite computation, since the process on $\mathrm{Fin}\ k$ is decidable by brute force for each fixed instance.
--
--   **Formalization Note.** `proc`, `Jg` and `JJ` are those of `Definitions.Def_Cycbp_ChordBase`; $\top$ is the complete graph on $\mathrm{Fin}\ k$.
--
--   **Why this is a variation.** Why this is a variation. The odd case was proved in the December 2026 wave (`Cycbp.JJ_top_half`, corroborated Proved); this poses the missing even case at the first even size $k=6$, with the parity of the chord kept as the hypothesis the small cases identify.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Even analogue of Cycbp.JJ_top_half (Proved on Prove2Me, Dec 2026), Definitions.Def_Cycbp_ChordBase / Def_Cycbp_Basic. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

/-- Even analogue of `Cycbp.JJ_top_half` (Proved, odd `k`): for even `k ≥ 6`
and an even chord position `j`, the `C_k`-bootstrap process on `J(k, j)`
reaches the complete graph by round `k / 2`. -/
theorem JJ_top_half_even {k j : Nat} (hk6 : 6 ≤ k) (hke : k % 2 = 0) (hj2 : 2 ≤ j)
    (hje : j % 2 = 0) (hjk : j + 2 ≤ k) : proc k (Jg k j) (k / 2) = ⊤ := by sorry

end Cycbp
