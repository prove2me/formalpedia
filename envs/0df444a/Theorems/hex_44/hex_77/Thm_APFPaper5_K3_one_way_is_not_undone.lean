-- Prove2me | Theorems.hex_44.hex_77.Thm_APFPaper5_K3_one_way_is_not_undone
-- name    : APFPaper5.K3.one_way_is_not_undone
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T22:33:12.176213+00:00
-- url     : https://prove2.me/theorems/4477f985-6a0d-494d-94ca-6c7a1097aca0
-- title:
--   A finite non-erasing one-way relation need not be undoable
-- statement:
--   The Boolean relation containing only the false-to-true edge has one outcome and erases nothing, but is not undoable.
--
--   Publication scope: State all four requirements: finite places plus the three predicates. The counterexamples are small relations, not worlds of all eight inputs; they do not establish necessity of every possible formulation or physical irreversibility.
-- source:
--   ['C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/source/Theorems/Thm_APFPaper5_K3_undone_where_it_lands.lean:97 (source SHA256 637e4a340c6b6ce0d84cf7cf0f24a0ee0693c8ea1f323cca1acce15bff8bc104; APFPaper5.K3.one_way_is_not_undone)', 'C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/reviews/rv2_v66_v22_review.json (SHA256 365ce42aeeada41fa76b7443fe2b5af6017c7fdeb2bb28169266b6dbba622948; modules[Theorems.Thm_APFPaper5_K3_undone_where_it_lands].declarations[APFPaper5.K3.one_way_is_not_undone])']

import Definitions.hex_5a.hex_ac.Def_APFPaper5_K3_UndoneWhereItLands
import Definitions.hex_ef.hex_42.Def_APFPaper5_K3_Continuity
import Theorems.hex_c5.hex_ae.Thm_APFPaper5_K3_undo_is_a_repeat
import Theorems.hex_ce.hex_d0.Thm_APFPaper5_K3_kept_along_the_hold
import Theorems.hex_a7.hex_4c.Thm_APFPaper5_K3_every_state_comes_to_return
import Theorems.hex_42.hex_c2.Thm_APFPaper5_K3_occupant_settles
import Theorems.hex_cc.hex_d3.Thm_APFPaper5_K3_finite_of_separating_family
import Theorems.hex_e6.hex_3b.Thm_APFB01_every_object_comes_to_return

set_option autoImplicit false
namespace APFPaper5.K3
end APFPaper5.K3
open APFPaper5.K3
universe u

theorem APFPaper5.K3.one_way_is_not_undone :
    OneOutcome (fun u v : Bool => u = false ∧ v = true) ∧
      ErasesNothing (fun u v : Bool => u = false ∧ v = true) ∧
      ¬ UndoneWhereItLands (fun u v : Bool => u = false ∧ v = true) := by sorry
