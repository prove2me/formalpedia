-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.mem_ideal_smul_top_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:17.4885+00:00
-- url     : https://prove2.me/submissions/41b6dde0-8e8c-4aac-a17d-5f8d1767dd7e

import Mathlib
import Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
theorem solution (J : Ideal R) (a : R) :
    a ∈ (J • ⊤ : Submodule R R) ↔ a ∈ J := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
