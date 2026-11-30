-- Prove2me | Theorems.hex_3d.hex_ba.Thm_BKAR_Forest_mixedPartialList_interpWithFill_eq_allBranchesExpansion
-- name    : BKAR.Forest.mixedPartialList_interpWithFill_eq_allBranchesExpansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:58:18.624882+00:00
-- url     : https://prove2.me/theorems/3dbabd03-6773-59fb-93e3-3f6aa65cda81
-- title:
--   Forest: mixed Partial List interp With Fill eq all Branches Expansion
-- statement:
--   The all-branches induction invariant: expanding every active edge for `n`
--   layers preserves the current fill-parameter remainder.
--
--   Source: https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/OrderedAssembly/AllBranches.lean#L202-L280
-- source:
--   https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/OrderedAssembly/AllBranches.lean#L202-L280

import Definitions.hex_63.hex_d9.Def_BKAR_CubePartition_Support
import Definitions.hex_25.hex_65.Def_BKAR_OrderedAssembly_LocalRecursion
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Theorems.hex_d3.hex_a8.Thm_BKAR_EdgePath_IsSimplePath_reverse

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem BKAR.Forest.mixedPartialList_interpWithFill_eq_allBranchesExpansion
    (choices : ActiveExtensionChoice V) :
    ∀ (n : Nat) (F : Forest V) (pref : List (Edge V))
      (prefixTs : List ℝ) (top : ℝ) (ρ : (Edge V → ℝ) → ℝ),
      pref.toFinset = F.edges →
      prefixTs.length = pref.length →
      allBranchesAnalytic choices n F pref prefixTs top ρ →
      mixedPartialList pref.reverse ρ
        (F.interpWithFill (F.paramsOfOrder pref prefixTs) top) =
        allBranchesExpansion choices n F pref prefixTs top ρ
  := by sorry
