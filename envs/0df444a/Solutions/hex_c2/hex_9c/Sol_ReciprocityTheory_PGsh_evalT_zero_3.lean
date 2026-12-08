-- Prove2me | solution 3 for ReciprocityTheory.PGsh.evalT_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:53:15.514499+00:00
-- url     : https://prove2.me/submissions/be269e4a-f156-4133-87a3-03e582b8d1ef

import Definitions.hex_b5.hex_b3.Def_ReciprocityTheory_DualLattices_ModuliPointsState
import Definitions.hex_8a.hex_41.Def_ReciprocityTheory_DualLattices_NilSurjOfSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
variable {M : Type u} [AddCommGroup M] [Module R₀ M]
theorem solution {A : Type u} [CommRing A] [Algebra R₀ A] (H : M →ₗ[R₀] A) (K : Submodule R₀ A) :
    evalT H K 0 = 0 := by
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
  | (try unfold evalT; first | rfl | simp_all | ring | omega | grind | aesop)
