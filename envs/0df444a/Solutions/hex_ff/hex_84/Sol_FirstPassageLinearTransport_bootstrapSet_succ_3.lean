-- Prove2me | solution 3 for FirstPassageLinearTransport.bootstrapSet_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:11.14814+00:00
-- url     : https://prove2.me/submissions/f2083f52-9855-44e5-8dab-a0b239715261

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_3f.hex_b0.Def_FirstPassageLinearTransport_VaryingDensity
import Definitions.hex_37.hex_c7.Def_FirstPassageLinearTransport_Bootstrap
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
noncomputable section
theorem solution {r eta : ℝ} (p : StageSetup r eta) (R : ℕ) :
    bootstrapSet p (R + 1) = firstPassagePullback p (bootstrapSet p R) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold bootstrapSet; try unfold firstPassagePullback; first | rfl | omega | ring | norm_num | simp_all | grind)
