-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.WeilDivisor.exists_local_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:02:55.586324+00:00
-- url     : https://prove2.me/submissions/7a173849-4e71-4edd-9430-94dde31568c3

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Theorems.hex_29.hex_5d.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_ord_zero
import Theorems.hex_8d.hex_f7.Thm_GroundTheory_Arith_SchemeCoh_exists_local_uniformizer
import Theorems.hex_88.hex_7f.Thm_GroundTheory_Arith_SchemeCoh_principalDivisor_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
namespace WeilDivisor
theorem _root_.solution (D : WeilDivisor X) (x : X) :
    ∃ (V : X.Opens) (g : (X.functionField)ˣ), x ∈ V ∧
      ∀ Z : PrimeDivisor X, Z.point ∈ V → principalDivisor (Additive.ofMul g) Z = D Z := by
  classical
  have H : ∀ Y : PrimeDivisor X, ∃ u : (X.functionField)ˣ, Y.point ⤳ x →
      Y.ord (u : X.functionField) = 1 ∧
      ∀ Z : PrimeDivisor X, Z.point ⤳ x → Z ≠ Y → Z.ord (u : X.functionField) = 0 := by
    intro Y
    by_cases hY : Y.point ⤳ x
    · obtain ⟨U, hU, a, -, h1, h0⟩ := exists_local_uniformizer x Y hY
      have ha : X.germToFunctionField U a ≠ 0 := by
        intro h
        rw [h, PrimeDivisor.ord_zero] at h1
        exact zero_ne_one h1
      exact ⟨Units.mk0 _ ha, fun _ => ⟨h1, h0⟩⟩
    · exact ⟨1, fun h => absurd h hY⟩
  choose u hu using H
  set S : Finset (PrimeDivisor X) := D.support.filter (fun Y => Y.point ⤳ x)
  set g : (X.functionField)ˣ := ∏ Y ∈ S, u Y ^ D Y
  have hdiv : ∀ Z : PrimeDivisor X, Z.point ⤳ x → principalDivisor (Additive.ofMul g) Z = D Z := by
    intro Z hZ
    have hsum : principalDivisor (Additive.ofMul g) =
        ∑ Y ∈ S, D Y • principalDivisor (Additive.ofMul (u Y)) := by
      simp only [g, ofMul_prod, ofMul_zpow, map_sum, map_zsmul]
    rw [hsum, Finset.sum_apply']
    simp only [Finsupp.smul_apply, smul_eq_mul, principalDivisor_apply]
    by_cases hZS : Z ∈ S
    · rw [Finset.sum_eq_single Z]
      · rw [((hu Z) hZ).1, mul_one]
      · intro Y hY hYZ
        have hYx : Y.point ⤳ x := (Finset.mem_filter.mp hY).2
        rw [((hu Y) hYx).2 Z hZ (Ne.symm hYZ), mul_zero]
      · exact fun h => absurd hZS h
    · have hDZ : D Z = 0 := by
        by_contra hne
        exact hZS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hZ⟩)
      rw [hDZ]
      refine Finset.sum_eq_zero fun Y hY => ?_
      have hYx : Y.point ⤳ x := (Finset.mem_filter.mp hY).2
      have hYZ : Z ≠ Y := fun h => hZS (h ▸ hY)
      rw [((hu Y) hYx).2 Z hZ hYZ, mul_zero]
  set T : Finset (PrimeDivisor X) :=
    (D.support ∪ (principalDivisor (Additive.ofMul g)).support).filter (fun Z => ¬ Z.point ⤳ x)
  have hT : IsClosed (⋃ Z ∈ T, closure {Z.point}) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨(⋃ Z ∈ T, closure {Z.point})ᶜ, hT.isOpen_compl⟩, g, ?_, ?_⟩
  · show x ∈ (⋃ Z ∈ T, closure {Z.point})ᶜ
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro Z hZ hxZ
    exact (Finset.mem_filter.mp hZ).2 (specializes_iff_mem_closure.mpr hxZ)
  · intro Z hZV
    by_cases hZx : Z.point ⤳ x
    · exact hdiv Z hZx
    · have hZT : Z ∉ T := by
        intro hZT
        have : Z.point ∈ (⋃ Z ∈ T, closure {Z.point}) :=
          Set.mem_biUnion hZT (subset_closure rfl)
        exact hZV this
      simp only [T, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff, not_and,
        not_not] at hZT
      by_cases h1 : D Z = 0
      · rw [h1]
        by_contra h2
        exact hZx (hZT (Or.inr h2))
      · exact absurd (hZT (Or.inl h1)) hZx
end WeilDivisor
end GroundTheory.Arith.SchemeCoh
