-- Prove2me | solution 2 for BKAR.Forest.allBranchesAnalytic_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:17.71104+00:00
-- url     : https://prove2.me/submissions/c8acb1a1-6c13-4eaf-9597-a6b834b81043

import Mathlib
import Definitions.hex_63.hex_d9.Def_BKAR_CubePartition_Support
import Definitions.hex_25.hex_65.Def_BKAR_OrderedAssembly_LocalRecursion
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 120000
theorem solution
    (choices : ActiveExtensionChoice V)
    (F : Forest V) (pref : List (Edge V)) (prefixTs : List ℝ)
    (top : ℝ) (ρ : (Edge V → ℝ) → ℝ) :
    allBranchesAnalytic choices 0 F pref prefixTs top ρ := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
