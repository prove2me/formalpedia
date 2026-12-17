-- Prove2me | solution 1 for Young.Hybrid.piece_split
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:33:01.676732+00:00
-- url     : https://prove2.me/submissions/8afb9f27-01fd-46cc-b08c-2e031617f1fc

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_33.hex_56.Thm_Young_Hybrid_dual_shift0
import Theorems.hex_13.hex_2c.Thm_Young_Hybrid_summable_pairCoef_dualW
import Theorems.hex_08.hex_3e.Thm_Young_Hybrid_xc_pos
import Mathlib

/-!
# The split of an off-diagonal pair kernel (Theorem 1.5, stage E)

Combining the dual expansion, the Möbius expansion of the Euler factors and the shift past
`s = 1/2`, an off-diagonal pair kernel is the elementary polar term plus three error pieces
(`pairKernel_split`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid







/-! ### The dual weights -/









theorem dualW_shift {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℕ} (hx : 0 < x) :
    dualW q M χs u N (-ε) x = polar0 M χs u N x + dualW q M χs u N (1 - ε) x := by
  unfold dualW polar0
  rw [dual_shift0 χs u hN hε hε2 hx, mul_add]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp



/-! ### Splitting a `tsum` along a finite set -/

theorem tsum_split_finset {ι : Type*} [DecidableEq ι] {f : ι → ℂ} (hf : Summable f) (S : Finset ι) :
    ∑' c, f c = ∑ c ∈ S, f c + ∑' c, (if c ∈ S then 0 else f c) := by
  have h1 : Summable fun c ↦ if c ∈ S then f c else 0 :=
    summable_of_ne_finset_zero (s := S) fun c hc ↦ if_neg hc
  have h2 : Summable fun c ↦ if c ∈ S then 0 else f c :=
    (hf.sub h1).congr fun c ↦ by split_ifs <;> simp
  calc ∑' c, f c = ∑' c, ((if c ∈ S then f c else 0) + (if c ∈ S then 0 else f c)) :=
        tsum_congr fun c ↦ by split_ifs <;> simp
    _ = ∑' c, (if c ∈ S then f c else 0) + ∑' c, (if c ∈ S then 0 else f c) := h1.tsum_add h2
    _ = _ := by rw [tsum_eq_sum (s := S) (fun c hc ↦ if_neg hc), sum_ite_mem, inter_self]









/-! ### Truncation -/



theorem mem_copLe {Y : ℝ} {c : CopPair} : c ∈ copLe Y ↔ (xc c : ℝ) ≤ Y := by
  unfold copLe
  rw [mem_filter, mem_subtype, mem_product, mem_range, mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have hY : 0 ≤ Y := le_trans (Nat.cast_nonneg _) h
    have h1 : c.1.1 + 1 ≤ xc c := by unfold xc; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : c.1.2 + 1 ≤ xc c := by unfold xc; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hx : xc c ≤ ⌊Y⌋₊ := Nat.le_floor h
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem copLe_mono {Y Y' : ℝ} (h : Y' ≤ Y) : copLe Y' ⊆ copLe Y := fun c hc ↦
  mem_copLe.2 ((mem_copLe.1 hc).trans h)







end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- **The truncated split of one Möbius piece.** -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ M) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) {Y Ys : ℝ} (hY : Ys ≤ Y) :
    ∑' c : CopPair, pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c) =
      ∑ c ∈ copLe Y, pairCoef χ u c.1 * polar0 M χs u N (xc c) -
        ∑ c ∈ copLe Y \ copLe Ys, pairCoef χ u c.1 * polar0 M χs u N (xc c) +
        ∑ c ∈ copLe Ys, pairCoef χ u c.1 * dualW q M χs u N (1 - ε) (xc c) +
        ∑' c : CopPair, (if c ∈ copLe Ys then 0 else
          pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c)) := by
  have hs := (summable_pairCoef_dualW χs (χ := χ) u hN hε hε2.le 1).congr fun c ↦ by
    rw [one_mul]
  rw [tsum_split_finset hs (copLe Ys)]
  congr 1
  have h1 : ∑ c ∈ copLe Ys, pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c) =
      ∑ c ∈ copLe Ys, pairCoef χ u c.1 * polar0 M χs u N (xc c) +
        ∑ c ∈ copLe Ys, pairCoef χ u c.1 * dualW q M χs u N (1 - ε) (xc c) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [dualW_shift χs u hN hε hε2 (xc_pos c)]
    ring
  have h2 := sum_sdiff (f := fun c ↦ pairCoef χ u c.1 * polar0 M χs u N (xc c)) (copLe_mono hY)
  rw [h1, ← h2]
  ring
