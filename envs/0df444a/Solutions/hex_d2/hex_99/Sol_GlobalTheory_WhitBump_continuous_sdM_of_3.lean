-- Prove2me | solution 3 for GlobalTheory.WhitBump.continuous_sdM_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:23:24.451486+00:00
-- url     : https://prove2.me/submissions/16a5582a-92c4-4384-9cd4-cdaa58ab6d98

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerBumpArchimedeanFactorOneNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable {E} {n : ℕ}
theorem solution : Continuous fun x : Lie E n => sdM (Matrix.of x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Lie; try unfold sdM; try unfold Matrix.of; first | fun_prop | continuity | measurability | simp_all | aesop)
