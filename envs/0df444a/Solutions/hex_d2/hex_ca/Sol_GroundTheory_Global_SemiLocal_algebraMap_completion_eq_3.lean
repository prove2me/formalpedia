-- Prove2me | solution 3 for GroundTheory.Global.SemiLocal.algebraMap_completion_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:11:06.615604+00:00
-- url     : https://prove2.me/submissions/b6b80caa-b154-4f06-b770-b950cc107150

import Mathlib
import Definitions.hex_3d.hex_9b.Def_GroundTheory_GlobalFields_SemilocalAlgebras_ContinuousCompletionMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.SemiLocal
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
theorem solution :
    algebraMap (v.adicCompletion K) (w.adicCompletion L) = completionMap v w := by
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
  | (try unfold algebraMap; try unfold v.adicCompletion; try unfold w.adicCompletion; first | rfl | ring | abel | norm_num | simp_all | grind)
