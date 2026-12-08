-- Prove2me | solution 4 for GlobalTheory.cechComplexMap_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:14.027932+00:00
-- url     : https://prove2.me/submissions/f1ec96bf-d784-4f68-abd4-85bc081f67dc

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
universe v v' u u'
open GlobalTheory
variable {ι : Type} [LinearOrder ι] {R : Type u} [Ring R]
theorem solution {A B : Cube.{v} ι R} (φ : A ⟶ B) (p : ℕ) :
    (cechComplexMap φ).f p = ModuleCat.ofHom (Cube.termMap φ (p + 1)) := by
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
  | (try unfold cechComplexMap; try unfold ModuleCat.ofHom; try unfold Cube.termMap; first | rfl | omega | ring | norm_num | simp_all | grind)
