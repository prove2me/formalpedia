-- Prove2me | solution 1 for BKAR.Forest.allBranchesExpansion_eq_boundaryExpansion_of_activeEdges_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:43:05.124204+00:00
-- url     : https://prove2.me/submissions/99dcb77a-044a-4d0b-9ce9-8aca3908427f

import Definitions.hex_63.hex_d9.Def_BKAR_CubePartition_Support
import Definitions.hex_25.hex_65.Def_BKAR_OrderedAssembly_LocalRecursion
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Theorems.hex_31.hex_02.Thm_BKAR_Forest_allBranchesExpansion_zero
import Theorems.hex_b1.hex_bd.Thm_BKAR_Forest_allBranchesExpansion_succ
import Theorems.hex_7b.hex_f8.Thm_BKAR_Forest_allBranchesBoundaryExpansion_zero
import Theorems.hex_f1.hex_ba.Thm_BKAR_Forest_allBranchesBoundaryExpansion_succ
import Theorems.hex_d3.hex_a8.Thm_BKAR_EdgePath_IsSimplePath_reverse
import Theorems.hex_d7.hex_5c.Thm_BKAR_Forest_ActiveExtension_activeEdges_card_lt
import Theorems.hex_53.hex_74.Thm_BKAR_Forest_EdgeExtension_activeEdges_card_lt
import Theorems.hex_1a.hex_a7.Thm_BKAR_Forest_mixedPartialList_interpWithFill_eq_standardInterp_of_activeEdges_eq_empty


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution
    (choices : ActiveExtensionChoice V) :
    ∀ (n : Nat) (F : Forest V) (pref : List (Edge V))
      (prefixTs : List ℝ) (top : ℝ) (ρ : (Edge V → ℝ) → ℝ),
      F.activeEdges.card ≤ n →
      allBranchesExpansion choices n F pref prefixTs top ρ =
        allBranchesBoundaryExpansion choices n F pref prefixTs top ρ
  | 0, F, pref, prefixTs, top, ρ, hle => by
      have hcard : F.activeEdges.card = 0 :=
        Nat.eq_zero_of_le_zero hle
      have hF : F.activeEdges = ∅ :=
        Finset.card_eq_zero.mp hcard
      rw [allBranchesExpansion_zero, allBranchesBoundaryExpansion_zero]
      rw [F.mixedPartialList_interpWithFill_eq_standardInterp_of_activeEdges_eq_empty
        pref.reverse (F.paramsOfOrder pref prefixTs) ρ top hF]
  | n + 1, F, pref, prefixTs, top, ρ, hle => by
      rw [allBranchesExpansion_succ, allBranchesBoundaryExpansion_succ]
      apply congrArg
        (fun r =>
          mixedPartialList pref.reverse ρ
            (F.standardInterp (F.paramsOfOrder pref prefixTs)) + r)
      apply Finset.sum_congr rfl
      intro e _
      apply intervalIntegral.integral_congr
      intro t _
      have hlt :
          (choices F e).forest.activeEdges.card < F.activeEdges.card :=
        (choices F e).activeEdges_card_lt
      have hchild_le : (choices F e).forest.activeEdges.card ≤ n :=
        Nat.lt_succ_iff.mp (hlt.trans_le hle)
      exact
        solution
          choices n (choices F e).forest (pref ++ [e.val])
          (prefixTs ++ [t]) t ρ hchild_le
end BKAR.Forest
