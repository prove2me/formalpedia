-- Prove2me | solution 1 for GlobalTheory.FunctorialityH2.map_H2_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:05.375076+00:00
-- url     : https://prove2.me/submissions/1f612095-e72c-4b3f-8da6-27819b4d24f5

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Theorems.hex_ee.hex_3b.Thm_GlobalTheory_FunctorialityH2_map_H2_zero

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
namespace GlobalTheory.FunctorialityH2
theorem _root_.solution {ι : Type*} (s : Finset ι) (u : ι → M →ₗ[R] M') (hu : ∀ j, Continuous (u j))
    (hue : ∀ j g m, u j (rho g m) = rho' g (u j m))
    (hs : Continuous ((∑ j ∈ s, u j : M →ₗ[R] M') : M → M'))
    (hse : ∀ g m, (∑ j ∈ s, u j) (rho g m) = rho' g ((∑ j ∈ s, u j) m)) :
    mapH2 rho rho' (∑ j ∈ s, u j) hs hse = ∑ j ∈ s, mapH2 rho rho' (u j) (hu j) (hue j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact map_H2_zero rho rho' _ _
  | insert a s ha ih =>
    have hc : Continuous ((∑ j ∈ s, u j : M →ₗ[R] M') : M → M') := by
      have := continuous_finset_sum s (fun j _ => hu j)
      convert this using 1; ext x; simp
    have he : ∀ g m, (∑ j ∈ s, u j) (rho g m) = rho' g ((∑ j ∈ s, u j) m) := by
      intro g m; simp only [LinearMap.sum_apply, map_sum, hue]
    rw [map_H2_congr rho rho' (Finset.sum_insert ha) hs hse
        ((hu a).add hc) (fun g m => by simp only [LinearMap.add_apply, hue, he, map_add]),
      map_H2_add rho rho' _ _ (hu a) (hue a) hc he, ih hc he, Finset.sum_insert ha]
end GlobalTheory.FunctorialityH2
