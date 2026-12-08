-- Prove2me | solution 2 for GlobalTheory.cohOn.moduleOfRingHom_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:10:02.317564+00:00
-- url     : https://prove2.me/submissions/880e16f1-3835-4e21-9183-833227a5c366

import Mathlib
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ToAbSheafPreservesFiniteLimits
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}}
open GlobalTheory.cohOn
theorem solution {R : Type v} [CommRing R] (f : R →+* Γ(X, ⊤)) {F : X.Modules}
    {U : X.Opens} {n : ℕ} (r : R) (x : cohOn F U n) :
    letI := moduleOfRingHom f F U n
    r • x = f r • x := by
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
  | (try unfold moduleOfRingHom; first | rfl | omega | ring | norm_num | simp_all | grind)
