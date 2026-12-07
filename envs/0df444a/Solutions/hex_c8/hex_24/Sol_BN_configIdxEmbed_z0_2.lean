-- Prove2me | solution 2 for BN.configIdxEmbed_z0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:47.830999+00:00
-- url     : https://prove2.me/submissions/49df7860-a7bd-40d8-abbd-4a5615ed9361

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
theorem solution :
    configIdxEmbed (idxZ0 : ConfigIdx k p) = (idxZ0 : ConfigIdx k (p + 1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
