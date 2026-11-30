-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys15
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T00:36:04.636474+00:00
-- url     : https://prove2.me/submissions/968f7a5a-c171-420b-a67e-8748c840c54d

import Definitions.hex_6e.hex_b2.Def_Sensitivity213981Formal_Endpoint22PackedTree015
import Definitions.hex_4a.hex_3f.Def_Sensitivity213981Formal_Endpoint22RecordTreeData015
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
theorem keys15_0 : subtree15_0.checkKeys=true := by decide +kernel
theorem keys15_1 : subtree15_1.checkKeys=true := by decide +kernel
theorem keys15_2 : subtree15_2.checkKeys=true := by decide +kernel
theorem keys15_3 : subtree15_3.checkKeys=true := by decide +kernel
theorem keys15_4 : subtree15_4.checkKeys=true := by decide +kernel
theorem keys15_5 : subtree15_5.checkKeys=true := by decide +kernel
theorem keys15_6 : subtree15_6.checkKeys=true := by decide +kernel
theorem keys15_7 : subtree15_7.checkKeys=true := by decide +kernel
theorem keys15 : subtree15.checkKeys=true := by
  simp only [subtree15,Tree.checkKeys,keys15_0,keys15_1,keys15_2,keys15_3,keys15_4,keys15_5,keys15_6,keys15_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree15)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys15
