-- Prove2me | Theorems.hex_0b.hex_4d.Thm_P06_ANDEncodingIncidenceTreewidthBound
-- name    : P06_ANDEncodingIncidenceTreewidthBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:36:33.326498+00:00
-- url     : https://prove2.me/theorems/0b4d4236-0283-512c-9adb-2d52966fe0bb
-- title:
--   Exact AND-output CNF incidence width bounds source graph width
-- statement:
--   Take finite vertex and edge-ID sets, separately injective input and edge-output ports into the variables of a signed CNF, and a finite tree decomposition of its actual variable-clause incidence graph of width w. Suppose that for every input/output assignment the CNF has a satisfying extension if and only if each edge output is exactly the AND of its two endpoint inputs. Then the undirected simple source graph whose edges are the distinct endpoint pairs (self-loops ignored) has a finite tree decomposition of width at most 20(w+1), and hence at most 45(w+1). The graph can be disconnected and edge IDs may repeat the same undirected pair; input and output maps need not have disjoint ranges. The theorem constructs a finite decomposition existentially; it asserts no running-time or efficient-construction bound.
-- source:
--   Compose the actual source-graph 5b marked-separator theorem with the public converse from marked 2/3 separators to a finite tree decomposition of width at most 4s.

import Definitions.hex_42.hex_c6.Def_P06_ANDEncodingTreewidthModel

theorem P06_ANDEncodingIncidenceTreewidthBound : ANDEncodingTreewidth.Statement := by sorry
