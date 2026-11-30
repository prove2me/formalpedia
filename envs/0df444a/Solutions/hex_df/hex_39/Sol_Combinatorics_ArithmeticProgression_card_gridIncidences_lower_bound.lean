-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.card_gridIncidences_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:57.922136+00:00
-- url     : https://prove2.me/submissions/b9d23e18-6da5-4a31-815f-498abcb32a3d

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (m n D W : ℕ) (hW : m * D ≤ W)
    (A : Finset ℕ) (hAn : A ⊆ range n) :
    #(A ∩ Icc W (n - W)) * D * m ≤ #(gridIncidences m n D A) := by
  let domain := ((A ∩ Icc W (n - W)) ×ˢ Icc 1 D) ×ˢ range m
  let f : ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) :=
    fun x ↦ ((x.1.1 - x.2 * x.1.2, x.1.2), x.2)
  have hdomaincard :
      #domain = #(A ∩ Icc W (n - W)) * D * m := by
    simp [domain, Nat.card_Icc]
  rw [← hdomaincard]
  change #domain ≤ #(gridIncidences m n D A)
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    change x ∈ domain at hx
    dsimp only [domain] at hx
    rw [Finset.mem_product, Finset.mem_product] at hx
    change f x ∈ gridIncidences m n D A
    rw [gridIncidences, Finset.mem_filter, Finset.mem_product, grids,
      Finset.mem_filter, Finset.mem_product]
    rcases hx with ⟨⟨hxA, hxd⟩, hxi⟩
    rw [Finset.mem_inter, Finset.mem_Icc] at hxA
    rw [Finset.mem_Icc] at hxd
    rw [Finset.mem_range] at hxi
    have hidW : x.2 * x.1.2 ≤ W := (Nat.mul_le_mul hxi.le hxd.2).trans hW
    have hidX : x.2 * x.1.2 ≤ x.1.1 := hidW.trans hxA.2.1
    constructor
    · refine ⟨?_, Finset.mem_range.mpr hxi⟩
      refine ⟨⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr hxd⟩, ?_⟩
      · exact (Nat.sub_le _ _).trans_lt (Finset.mem_range.mp (hAn hxA.1))
      · dsimp only [f, Prod.fst, Prod.snd]
        have : m * x.1.2 ≤ W := (Nat.mul_le_mul_left m hxd.2).trans hW
        omega
    · dsimp only [f, Prod.fst, Prod.snd]
      rw [Nat.sub_add_cancel hidX]
      exact hxA.1
  · intro x hx y hy hxy
    simp only [f, Prod.mk.injEq] at hxy
    change x ∈ domain at hx
    change y ∈ domain at hy
    dsimp only [domain] at hx hy
    rw [Finset.mem_product, Finset.mem_product] at hx hy
    rcases hx with ⟨⟨hxA, hxd⟩, hxi⟩
    rcases hy with ⟨⟨hyA, hyd⟩, hyi⟩
    rw [Finset.mem_inter, Finset.mem_Icc] at hxA hyA
    rw [Finset.mem_Icc] at hxd hyd
    rw [Finset.mem_range] at hxi hyi
    have hxsub : x.2 * x.1.2 ≤ x.1.1 :=
      (Nat.mul_le_mul hxi.le hxd.2).trans hW |>.trans hxA.2.1
    have hysub : y.2 * y.1.2 ≤ y.1.1 :=
      (Nat.mul_le_mul hyi.le hyd.2).trans hW |>.trans hyA.2.1
    apply Prod.ext
    · apply Prod.ext
      · rw [← Nat.sub_add_cancel hxsub, ← Nat.sub_add_cancel hysub, hxy.1.1,
          hxy.1.2, hxy.2]
      · exact hxy.1.2
    · exact hxy.2
end Combinatorics.ArithmeticProgression
