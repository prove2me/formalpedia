-- Prove2me | Theorems.hex_47.hex_6a.Thm_C6BipartiteDomination_paper11K3_right_degree_one_resource
-- name    : C6BipartiteDomination.paper11K3_right_degree_one_resource
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:58:27.153962+00:00
-- url     : https://prove2.me/theorems/476aea27-baf8-54d3-b79e-f525d2fbc2c7
-- title:
--   C6 Bipartite Domination: paper11 K3 right degree one resource
-- statement:
--   The C6 Bipartite Domination construction uses the paper11 K3 right degree one resource property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11.lean#L439-L473
-- source:
--   https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11.lean#L439-L473

import Definitions.hex_97.hex_83.Def_C6BipartiteDomination_PaperSection10
import Definitions.hex_53.hex_d8.Def_C6BipartiteDomination_PaperSection11
set_option autoImplicit true
open C6BipartiteDomination
open Finset BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem C6BipartiteDomination.paper11K3_right_degree_one_resource {D : Finset V}
    (hCan : CanonicalTwoLevelOptimum G D)
    (hmax : ∀ v, degreeTo G Finset.univ v ≤ 6) {u : V}
    (hu : u ∈ paper11K3RightVertices G D hCan hmax)
    (hdeg : paper11RightDegree (paper11K3Edges G D hCan hmax)
      (paper11K3Supports G D) u = 1) :
    4 ≤ vertexCharge G D u +
      ∑ q ∈ paper11K3Compensation G D hCan hmax u, externalCharge G D q := by sorry
