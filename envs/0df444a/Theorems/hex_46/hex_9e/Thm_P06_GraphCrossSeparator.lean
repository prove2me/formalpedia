-- Prove2me | Theorems.hex_46.hex_9e.Thm_P06_GraphCrossSeparator
-- name    : P06_GraphCrossSeparator
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:30:07.101828+00:00
-- url     : https://prove2.me/theorems/469e07f3-dafa-52d3-bd3d-84fe292650a6
-- title:
--   An incidence bag of size b gives a marked source graph separator of size at most 5b
-- statement:
--   Let a finite undirected graph be given by two endpoint maps on edge IDs. Let a finite signed-list CNF have separately injective input ports for vertices and output ports for edges. For every input and output assignment, require that a satisfying extension to all variables exists if and only if each output is the AND of its two input endpoints. For any valid incidence split with b separator variables and clauses in total, remove vertices whose input is in the separator, both endpoints of edges whose output is in the separator, and the endpoint opposite the output side of each edge crossing left and right. At most 5b vertices are removed. The remaining input sides and the removed set partition the source vertices, with no edge between the remaining sides in either orientation. Moreover, given a finite tree decomposition D of the actual CNF occurrence graph and any marked subset A of source vertices, there is a bag of size b at most D.width + 1 and a source partition L, Z, R with no L-R edge, |Z| at most 5b, 3|L ∩ A| at most 2|A|, and 3|R ∩ A| at most 2|A|.
-- source:
--   Reorient the AND endpoints edge by edge, apply the actual endpoint bound in both directions, and transfer marked balance from the incidence decomposition through the input ports.

import Definitions.hex_2f.hex_0f.Def_P06_GraphCrossSeparatorModel

theorem P06_GraphCrossSeparator : GraphCross.Statement := by sorry
