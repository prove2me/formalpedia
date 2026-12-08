-- Prove2me | solution 3 for GlobalTheory.FunctorialityH2.map_H2_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:44:54.42784+00:00
-- url     : https://prove2.me/submissions/09d0a8a5-19f3-40f5-a7b8-71906cb80b13

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {R : Type*} [CommRing R] {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable {M' : Type*} [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
variable {M'' : Type*} [AddCommGroup M''] [Module R M''] [TopologicalSpace M'']
  [IsTopologicalAddGroup M''] [ContinuousConstSMul R M'']
variable (rho : Representation R G M) (rho' : Representation R G M')
  (rho'' : Representation R G M'')
theorem solution (h0 : Continuous (0 : M →ₗ[R] M'))
    (h0e : ∀ g m, (0 : M →ₗ[R] M') (rho g m) = rho' g ((0 : M →ₗ[R] M') m)) :
    mapH2 rho rho' 0 h0 h0e = 0 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mapH2; try unfold rho; first | fun_prop | continuity | measurability | simp_all | aesop)
