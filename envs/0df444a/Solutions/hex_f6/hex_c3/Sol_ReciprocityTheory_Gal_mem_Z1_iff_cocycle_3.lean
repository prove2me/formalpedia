-- Prove2me | solution 3 for ReciprocityTheory.Gal.mem_Z1_iff_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:47:29.653628+00:00
-- url     : https://prove2.me/submissions/b4adbc36-05f6-4702-923f-abeb7d853335

import Mathlib
import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Gal
set_option linter.unusedVariables false
noncomputable section
open Representation
variable {R : Type*} [CommRing R]
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable (rho : Representation R G M)
theorem solution (f : G → M) :
    f ∈ Z1 rho ↔ Continuous f ∧ ∀ g h, f (g * h) = f g + rho g (f h) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rho; first | fun_prop | continuity | measurability | simp_all | aesop)
