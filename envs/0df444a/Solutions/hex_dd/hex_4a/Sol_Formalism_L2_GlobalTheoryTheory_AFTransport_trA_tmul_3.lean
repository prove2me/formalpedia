-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.AFTransport.trA_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:54:43.890604+00:00
-- url     : https://prove2.me/submissions/5fedaf26-19da-478d-84d7-9b5644d4c41e

import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.AFTransport
open Formalism.BasicNotions
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
theorem solution (x : X.B.I.E) (c : Formalism.MainNotions.S.Af X.B.I.F) :
    trA X (x ⊗ₜ[X.B.I.F] c) = Algebra.trace X.B.I.F X.B.I.E x • c := by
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
  | (try unfold trA; try unfold X.B.I.F; try unfold Algebra.trace; first | rfl | ring | abel | norm_num | simp_all | grind)
