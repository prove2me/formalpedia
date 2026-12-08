-- Prove2me | solution 3 for BN.configIdxEmbed_z0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:56.393825+00:00
-- url     : https://prove2.me/submissions/39b680bd-cbc6-4e56-880d-0b1080890520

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ConfigIdx; first | rfl | ring | abel | norm_num | simp_all | grind)
