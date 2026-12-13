-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.ColValS.eqv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:50:18.982384+00:00
-- url     : https://prove2.me/submissions/e593674d-5eb2-4f0b-a8d8-cd3b1238112a

import Mathlib
import Definitions.hex_ea.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfFin
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Definitions.hex_a9.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_NatInvMemIntW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (y : (D.sp.X 0).V) : eqv D y = crd y := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold eqv; try unfold crd; first | rfl | simp_all | ring | omega | grind | aesop)
