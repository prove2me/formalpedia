-- Prove2me | solution 3 for GlobalTheory.QCoh.sectionsEquivFromSpec_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:46.085488+00:00
-- url     : https://prove2.me/submissions/522e3b68-8e20-4c6b-92c2-d7317e5d3778

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X Y : Scheme.{u}}
variable (f : X ⟶ Y) (F : X.Modules) (G : Y.Modules) {U U' : X.Opens} {V V' : Y.Opens}
theorem solution (hU : IsAffineOpen U) (s : Γ(F, U)) :
    sectionsEquivFromSpec F hU s = F.presheaf.map (homOfLE (fromSpec_image_le hU ⊤)).op s := by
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
  | (try unfold sectionsEquivFromSpec; try unfold F.presheaf.map; try unfold fromSpec_image_le; first | rfl | simp_all | ring | omega | grind | aesop)
