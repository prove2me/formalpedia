-- Prove2me | solution 1 for ProperEqExtensive.Sec21.nfProperEqPoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:37:25.19193+00:00
-- url     : https://prove2.me/submissions/8e371c2d-4a7d-4519-a582-0325854750b0

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_25.hex_18.Thm_ProperEqExtensive_Sec2_properEqPoint_mem_hull

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem seqPoly_convex' (T : TFDP) : Convex ℝ T.seqPoly := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun j => ?_, fun σ => ?_⟩
  · simp [hx.1, hy.1, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1 j, hy.2.1 j]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.2 σ, hy.2.2 σ]

theorem pure_subset' (T : TFDP) : (T.pure : Set (Fin T.m → ℝ)) ⊆ T.seqPoly := by
  intro s hs
  simp only [TFDP.pure, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq] at hs
  obtain ⟨b, hb, rfl⟩ := hs
  exact hb.2

theorem nfProperEqPoint_mem' (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsNFProperEqPoint x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly := by
  intro i
  have h := Sec2.properEqPoint_mem_hull Γ.toVGame x hx i
  exact (convexHull_min (pure_subset' (Γ.T i)) (seqPoly_convex' (Γ.T i))) h

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsNFProperEqPoint x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly :=
  ProperEqExtensive.Sec21.nfProperEqPoint_mem' Γ x hx
