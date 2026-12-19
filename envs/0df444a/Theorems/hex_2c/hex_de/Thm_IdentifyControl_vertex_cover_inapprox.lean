-- Prove2me | Theorems.hex_2c.hex_de.Thm_IdentifyControl_vertex_cover_inapprox
-- name    : IdentifyControl.vertex_cover_inapprox
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:11:21.881938+00:00
-- url     : https://prove2.me/theorems/2cde5817-7fbd-5cc1-9435-cbc3f2f263a1
-- title:
--   Khot–Regev: under UGC, Vertex Cover has no $(2-\varepsilon)$-approximation unless $\mathrm P=\mathrm{NP}$
-- statement:
--   The hardness result for Vertex Cover cited in the proof of Theorem 4.4.
--
--   Assume the Unique Games Conjecture and $\mathrm P \ne \mathrm{NP}$, and let $\varepsilon > 0$. Then Vertex Cover is not approximable in polynomial time within the ratio $2 - \varepsilon$. That is, there is no polynomial-time algorithm and threshold $n_0$ such that, on every graph with at least $n_0$ edges, the algorithm outputs a number $v$ with
--
--   $$
--   \mathrm{OPT} \;\le\; v \;\le\; (2 - \varepsilon)\,|C| \qquad \text{for every vertex cover } C ,
--   $$
--
--   where $\mathrm{OPT}$ is the minimum size of a vertex cover.
--
--   The source states: "Under the unique games conjecture, Vertex Cover does not admit a $(2-\varepsilon)$-approximation for any $\varepsilon > 0$ unless $\mathrm P = \mathrm{NP}$ [Khot and Regev, 2008]." Khot and Regev show that, assuming UGC, it is NP-hard to distinguish graphs with an independent set of $(\tfrac12 - \delta)|V|$ vertices from graphs with no independent set of $\delta |V|$ vertices. An approximation algorithm in the above sense would separate the two cases.
--
--   **Formalization Note** `UGC` and `PneNP` are those of `IdentifyControl_Complexity` (as in Theorem 4.4). Graphs are Set Cover instances in which every point (edge) lies in exactly two subsets (vertices), see `IdentifyControl_VertexCover`; approximability is in value form, as in the published Set Cover thresholds.
-- source:
--   Khot and Regev 2008, Vertex cover might be hard to approximate to within 2 - eps, J. Comput. Syst. Sci. 74(3):335-349, main theorem; cited in Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_9c.hex_69.Def_IdentifyControl_VertexCover

set_option autoImplicit false

namespace IdentifyControl

theorem vertex_cover_inapprox (hUGC : UGC) (hPNP : PneNP) (ε : ℝ) (hε : 0 < ε) :
    ¬ VC.ApproximableWithin (2 - ε) := by sorry

end IdentifyControl
