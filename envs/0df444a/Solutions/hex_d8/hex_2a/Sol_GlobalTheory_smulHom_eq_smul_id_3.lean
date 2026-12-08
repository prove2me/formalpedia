-- Prove2me | solution 3 for GlobalTheory.smulHom_eq_smul_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:26.793486+00:00
-- url     : https://prove2.me/submissions/683b2682-af38-48b5-b854-f3c2b37483b1

import Mathlib
import Definitions.hex_c1.hex_72.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_SubsingletonOfSubsingletonFreeSheaf
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ToAbSheafPreservesFiniteLimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe w v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}}
theorem solution (F : X.Modules) (r : Γ(X, ⊤)) : smulHom F r = r • 𝟙 F := by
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
  | (try unfold smulHom; first | rfl | simp_all | ring | omega | grind | aesop)
