-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_5_A
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T13:57:17.697409+00:00
-- url     : https://prove2.me/submissions/a6d5c391-9934-4f9d-9262-665cd088f984

import Definitions.hex_7b.hex_88.Def_AlmostLinSubsetSum_Main_Geometry

set_option autoImplicit false

open AlmostLinSubsetSum.Main

theorem solution {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsConvexBody K)
    (p y : Fin d → ℝ) (hp : p ∈ K) (hy : y ∈ K)
    (hmeet : (macbeathRegion K (1 / 5) p ∩ macbeathRegion K (1 / 5) y).Nonempty) :
    macbeathRegion K (1 / 5) y ⊆ macbeathRegion K 1 p := by
  obtain ⟨m, ⟨_, ⟨u, hu, rfl⟩, hpm⟩, ⟨_, ⟨v, hv, rfl⟩, hym⟩⟩ := hmeet
  rintro x ⟨_, ⟨w, hw, rfl⟩, hx⟩
  change p + u ∈ K ∧ p - u ∈ K at hu
  change y + v ∈ K ∧ y - v ∈ K at hv
  change y + w ∈ K ∧ y - w ∈ K at hw
  have convex := hK.2.1
  have hpos : x ∈ K := by
    rw [← hx]
    convert convex hy hw.1 (a := 4 / 5) (b := 1 / 5) (by norm_num) (by norm_num)
      (by norm_num) using 1
    ext i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hthird : y - (3 / 5 : ℝ) • w ∈ K := by
    convert convex hy hw.2 (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num)
      (by norm_num) using 1
    ext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmid := convex hu.2 hv.1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have hneg : p - (x - p) ∈ K := by
    convert convex hmid hthird (a := 2 / 3) (b := 1 / 3) (by norm_num) (by norm_num)
      (by norm_num) using 1
    ext i
    have h := congrFun (hpm.trans hym.symm) i
    have hxi := congrFun hx i
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h hxi ⊢
    linarith
  refine ⟨x - p, ⟨x - p, ⟨?_, hneg⟩, one_smul ℝ _⟩, ?_⟩
  · simpa only [add_sub_cancel] using hpos
  · abel
