-- Prove2me | solution 1 for BKAR.Forest.allBranchesBoundaryExpansion_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:57:50.329952+00:00
-- url     : https://prove2.me/submissions/ac51e1ec-c394-4fb5-808d-f2c5791c3c77

import Definitions.hex_63.hex_d9.Def_BKAR_CubePartition_Support
import Definitions.hex_25.hex_65.Def_BKAR_OrderedAssembly_LocalRecursion
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Theorems.hex_d3.hex_a8.Thm_BKAR_EdgePath_IsSimplePath_reverse


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution
    (choices : ActiveExtensionChoice V) (n : Nat)
    (F : Forest V) (pref : List (Edge V)) (prefixTs : List ℝ)
    (top : ℝ) (ρ : (Edge V → ℝ) → ℝ) :
    allBranchesBoundaryExpansion choices (n + 1) F pref prefixTs top ρ =
      mixedPartialList pref.reverse ρ
        (F.standardInterp (F.paramsOfOrder pref prefixTs)) +
        Finset.sum F.activeEdges.attach
          (fun e => ∫ t in 0..top,
            allBranchesBoundaryExpansion choices n (choices F e).forest
              (pref ++ [e.val]) (prefixTs ++ [t]) t ρ) :=
  rfl
end BKAR.Forest
