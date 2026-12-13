-- Prove2me | solution 2 for Formalism.DoubleCosetMeasures.P.Phase.revF_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:34.999784+00:00
-- url     : https://prove2.me/submissions/d6cc7789-3458-4b91-b9db-41d2334f2faa

import Mathlib
import Definitions.hex_c1.hex_68.Def_Formalism_DoubleCosetMeasures_Statement
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open Formalism Formalism.DoubleCosetMeasures Formalism.DoubleCosetMeasures.P
open Formalism.DoubleCosetMeasures
open Formalism.DoubleCosetMeasures.P.Phase
theorem solution (s : List ℕ) (a : Fin s.sum) : (revF s a : ℕ) = revIn s a := by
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
  | (try unfold revIn; first | rfl | simp_all | ring | omega | grind | aesop)
