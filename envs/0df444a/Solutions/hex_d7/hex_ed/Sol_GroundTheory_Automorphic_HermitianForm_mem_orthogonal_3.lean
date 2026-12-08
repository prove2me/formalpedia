-- Prove2me | solution 3 for GroundTheory.Automorphic.HermitianForm.mem_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:46.607686+00:00
-- url     : https://prove2.me/submissions/3a99b942-7187-4c62-a24c-978e676b4f09

import Mathlib
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_b1.hex_51.Def_GroundTheory_AutomorphicForms_HermitianWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂]
open GroundTheory.Automorphic.HermitianForm
theorem solution (h : HermitianForm F E V) (U : Submodule E V) (y : V) :
    y ∈ h.orthogonal U ↔ ∀ x ∈ U, h.toSesq x y = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold h.orthogonal; try unfold h.toSesq; first | tauto | simp_all | grind | aesop)
