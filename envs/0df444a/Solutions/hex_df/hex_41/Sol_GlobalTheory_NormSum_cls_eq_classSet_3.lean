-- Prove2me | solution 3 for GlobalTheory.NormSum.cls_eq_classSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:34.82336+00:00
-- url     : https://prove2.me/submissions/1d362231-8e1d-40b6-9764-ecfbf9505201

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum
theorem solution (D : D7) (N : ℕ) (J : Subgroup (GA D N)) : Cls D N J = Formalism.UG.ClassSet (ratG D N) J := by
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
  | (try unfold Cls; try unfold Formalism.UG.ClassSet; try unfold ratG; first | rfl | omega | ring | norm_num | simp_all | grind)
