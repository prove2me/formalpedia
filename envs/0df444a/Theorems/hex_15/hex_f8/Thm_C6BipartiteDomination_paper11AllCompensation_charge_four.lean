-- Prove2me | Theorems.hex_15.hex_f8.Thm_C6BipartiteDomination_paper11AllCompensation_charge_four
-- name    : C6BipartiteDomination.paper11AllCompensation_charge_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:58:23.628598+00:00
-- url     : https://prove2.me/theorems/15f8cbaf-b518-50b3-b892-15271927516d
-- title:
--   C6 Bipartite Domination: paper11 All Compensation charge four
-- statement:
--   The C6 Bipartite Domination construction uses the paper11 All Compensation charge four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L570-L577
-- source:
--   https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L570-L577

import Definitions.hex_53.hex_d8.Def_C6BipartiteDomination_PaperSection11
import Definitions.hex_90.hex_96.Def_C6BipartiteDomination_PaperSection11_2
set_option autoImplicit true
open C6BipartiteDomination
open Finset BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem C6BipartiteDomination.paper11AllCompensation_charge_four {D : Finset V}
    (hCan : CanonicalTwoLevelOptimum G D)
    (hmax : ∀ v, degreeTo G Finset.univ v ≤ 6) {q : V}
    (hq : q ∈ paper11AllCompensation G D hCan hmax) :
    externalCharge G D q = 4 := by sorry
