-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.rows44
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T01:58:23.029522+00:00
-- url     : https://prove2.me/submissions/dd7d72e4-ee42-4b4b-9f9c-e3daf6624740

import Definitions.hex_08.hex_12.Def_Sensitivity213981Formal_Endpoint22PackedTree044
import Definitions.hex_79.hex_ed.Def_Sensitivity213981Formal_Endpoint22RecordTreeData044
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_50.hex_ba.Def_Sensitivity213981Formal_RelaxedPackedTreeMatch
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Theorems.hex_47.hex_25.Thm_Sensitivity213981Formal_ThreeBoundRelaxedPacked_Tree_matches_rows


namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint22Packed
open ThreeBoundRelaxedPacked









theorem shape44 : subtree44.Matches ThreeBoundEndpoint22Records.subtree44 := by
  simp only [subtree44,subtree44_0,subtree44_1,subtree44_2,subtree44_3,subtree44_4,subtree44_5,subtree44_6,subtree44_7,ThreeBoundEndpoint22Records.subtree44,Tree.Matches,eq_self_iff_true,and_self]
theorem rows44 : subtree44.rows=ThreeBoundEndpoint22Records.subtree44.elements := Tree.matches_rows _ _ shape44
end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} (List.{0} (List.{0} Nat))
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.rows
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree44)
  (Sensitivity213981Formal.ThreeBoundRecordLookup.Tree.elements
    Sensitivity213981Formal.ThreeBoundEndpoint22Records.subtree44) := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.rows44
