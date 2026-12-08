-- Prove2me | solution 3 for GlobalTheory.IdeleLogNormCompare.ord_eq_ord_vw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:27:44.319386+00:00
-- url     : https://prove2.me/submissions/21535c4c-af7a-4b7d-b0e2-1f5c87fd331e

import Mathlib
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_cd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleLogAbsoluteValueEqLogIdeleModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IdeleLogNormCompare
open GroundTheory.Global GroundTheory.Global.IdeleGroup GlobalTheory.Mem.Chr.CharModel
variable (E : Type) [Field E] [NumberField E]
theorem solution (d : (AdeleRing (𝓞 E) E)ˣ) (v : HeightOneSpectrum (𝓞 E)) :
    GroundTheory.Global.IdeleGroup.ord v d = GlobalTheory.Idele.ord_vw (finPart E d) v := by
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
  | (try unfold GroundTheory.Global.IdeleGroup.ord; try unfold GlobalTheory.Idele.ord_vw; try unfold finPart; first | rfl | ring | abel | norm_num | simp_all | grind)
