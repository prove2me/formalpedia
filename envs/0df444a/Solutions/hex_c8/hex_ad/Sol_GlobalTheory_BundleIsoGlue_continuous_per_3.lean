-- Prove2me | solution 3 for GlobalTheory.BundleIsoGlue.continuous_per
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:24:06.907596+00:00
-- url     : https://prove2.me/submissions/85a02c07-5369-4211-b0ca-589a5742a0f4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}
theorem solution (τ : Matrix (Fin g) (Fin g) ℂ) : Continuous (per τ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold per; first | fun_prop | continuity | measurability | simp_all | aesop)
