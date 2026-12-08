-- Prove2me | solution 3 for GroundTheory.Automorphic.HermitianForm.mem_selfAdjointTorus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:33.305585+00:00
-- url     : https://prove2.me/submissions/628b84f7-0eea-42ba-8de7-68316ed222a7

import Mathlib
import Definitions.hex_fd.hex_7b.Def_GroundTheory_AutomorphicForms_StableConjTorus
import Definitions.hex_c2.hex_f5.Def_GroundTheory_AutomorphicForms_StableConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
open GroundTheory.Automorphic.HermitianForm
variable (h : HermitianForm F E V)
variable (γ : h.unitaryGroup) [Fact (IsRegularSemisimple (γ : V ≃ₗ[E] V))]
theorem solution {c : TorusE (γ : V ≃ₗ[E] V)} :
    c ∈ h.selfAdjointTorus γ ↔ h.torusStar γ c = c := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold h.selfAdjointTorus; try unfold h.torusStar; first | tauto | simp_all | grind | aesop)
