-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.exists_many_of_density_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:35.678561+00:00
-- url     : https://prove2.me/submissions/b7e0cd0d-13e0-4a3f-802a-8cd12c96c72f

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
public import Theorems.hex_35.hex_d6.Thm_Combinatorics_ArithmeticProgression_denseGrids_card_lower_bound
public import Theorems.hex_92.hex_d1.Thm_Combinatorics_ArithmeticProgression_denseGrids_card_le_containedProgressions_mul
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
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : supersaturationBound k δ ≤ n) (A : Finset ℕ)
    (hAn : A ⊆ range n) (hA : δ * n ≤ #A) :
    supersaturationConstant k δ * n ^ 2 ≤ #(containedProgressions k n A) := by
  let m := densityTheoremBound k (δ / 2) + 1
  let C := ⌈16 * (m : ℝ) / δ⌉₊
  change 2 * C ≤ n at hn
  change δ / (8 * C * m ^ 2) * n ^ 2 ≤ #(containedProgressions k n A)
  let D := n / C
  let W := m * D
  have hm : 0 < m := by simp [m]
  have hC : 0 < C := Nat.one_le_ceil_iff.mpr (by positivity)
  have hCn : C ≤ n := by omega
  have hD : 0 < D := Nat.div_pos hCn hC
  have hCD : C * D ≤ n := by
    simpa only [D, Nat.mul_comm] using Nat.div_mul_le_self n C
  have hCbound : (16 : ℝ) * m ≤ δ * C := by
    have hceil : (16 : ℝ) * m / δ ≤ C := by
      simpa only [C] using Nat.le_ceil (16 * (m : ℝ) / δ)
    linarith [(div_le_iff₀ hδ).mp hceil]
  have hWsmall : (8 : ℝ) * W ≤ δ * n := by
    dsimp only [W]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hCbound (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hCD : (C : ℝ) * D ≤ n) hδ.le,
      Nat.cast_nonneg (α := ℝ) (m * D)]
  have hgood := denseGrids_card_lower_bound δ hδ m n D W hm (by simp [W])
    hWsmall A hAn hA
  have hmany := denseGrids_card_le_containedProgressions_mul k hk (δ / 2)
    (by positivity) m n D (by simp [m]) A hAn
  have hAPreal : δ / 4 * n * D ≤ (#(containedProgressions k n A) : ℝ) * m ^ 2 :=
    hgood.trans (by exact_mod_cast hmany)
  have hnCD : (n : ℝ) ≤ 2 * C * D := by
    have hnle : n ≤ C * (D + 1) := by
      have : C * D + n % C = n := Nat.div_add_mod n C
      have := Nat.mod_lt n hC
      rw [Nat.mul_add, Nat.mul_one]
      omega
    nlinarith [(by exact_mod_cast hnle : (n : ℝ) ≤ C * (D + 1)),
      (by exact_mod_cast hD : (1 : ℝ) ≤ D), Nat.cast_nonneg (α := ℝ) C]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hAPreal (by positivity : (0 : ℝ) ≤ 8 * (C : ℝ)),
    mul_le_mul_of_nonneg_left hnCD (mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) n))]
end Combinatorics.ArithmeticProgression
