-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys87
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T01:31:23.596588+00:00
-- url     : https://prove2.me/submissions/a98df533-0a85-42d6-ace7-9856c4a1358a

import Definitions.hex_7b.hex_b3.Def_Sensitivity213981Formal_Endpoint22PackedTree087
import Definitions.hex_44.hex_37.Def_Sensitivity213981Formal_Endpoint22RecordTreeData087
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


namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint22Packed
open ThreeBoundRelaxedPacked
theorem keys87_0 : subtree87_0.checkKeys=true := by decide +kernel
theorem keys87_1 : subtree87_1.checkKeys=true := by decide +kernel
theorem keys87_2 : subtree87_2.checkKeys=true := by decide +kernel
theorem keys87_3 : subtree87_3.checkKeys=true := by decide +kernel
theorem keys87_4 : subtree87_4.checkKeys=true := by decide +kernel
theorem keys87_5 : subtree87_5.checkKeys=true := by decide +kernel
theorem keys87_6 : subtree87_6.checkKeys=true := by decide +kernel
theorem keys87_7 : subtree87_7.checkKeys=true := by decide +kernel
theorem keys87 : subtree87.checkKeys=true := by
  simp only [subtree87,Tree.checkKeys,keys87_0,keys87_1,keys87_2,keys87_3,keys87_4,keys87_5,keys87_6,keys87_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree87)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys87
