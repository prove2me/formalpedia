-- Prove2me | solution 1 for Young.Hybrid.sum_norm_cPrim_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:42:01.509505+00:00
-- url     : https://prove2.me/submissions/e563691a-f1c4-456b-b071-c78307f960a6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

/-!
# Detecting primitivity (Theorem 1.5, stage C: Lemma 4.5)

For `q ≥ 1` there are coefficients `c(u)`, `u ∈ (ℤ/q)ˣ`, with `Σ_u |c(u)| ≤ τ(q)` and
`Σ_u c(u) ψ(u) = 1[ψ primitive]` for every Dirichlet character `ψ` mod `q`.

The paper's formula (4.13) sums `ψ(1 + (q/d) y)` over all `y mod d`, which is off by the
non-units among `1 + (q/d) y` (for instance `q = 2`, `ψ` trivial). We use the units version: let
`K_m = {u ∈ (ℤ/q)ˣ : u ≡ 1 (mod m)}` for `m ∣ q`. Then `|K_m|⁻¹ Σ_{u ∈ K_m} ψ(u) = 1[cond ψ ∣ m]`
(orthogonality on the subgroup `K_m`), and Möbius inversion over `d ∣ q` with `m = q/d` gives
`Σ_{d ∣ q} μ(d) 1[cond ψ ∣ q/d] = 1[cond ψ = q]`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid



variable {q : ℕ} [NeZero q]



theorem mem_kerSet_iff {m : ℕ} (hm : m ∣ q) (u : (ZMod q)ˣ) :
    u ∈ kerSet q m ↔ u ∈ (ZMod.unitsMap hm).ker := by
  rw [kerSet, mem_filter, MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_def]
  simp [ZMod.castHom_apply]

theorem one_mem_kerSet {m : ℕ} (hm : m ∣ q) : (1 : (ZMod q)ˣ) ∈ kerSet q m :=
  (mem_kerSet_iff hm 1).2 (one_mem _)

theorem card_kerSet_pos {m : ℕ} (hm : m ∣ q) : 0 < (kerSet q m).card :=
  card_pos.2 ⟨1, one_mem_kerSet hm⟩









end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {q : ℕ} [NeZero q]

/-- **Lemma 4.5, size**: `Σ_u |c(u)| ≤ τ(q)`. -/
theorem solution (q : ℕ) [NeZero q] :
    ∑ u : (ZMod q)ˣ, ‖cPrim q u‖ ≤ (q.divisors.card : ℝ) := by
  calc ∑ u : (ZMod q)ˣ, ‖cPrim q u‖
      ≤ ∑ u : (ZMod q)ˣ, ∑ d ∈ q.divisors, ‖(μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
          if u ∈ kerSet q (q / d) then 1 else 0‖ := sum_le_sum fun u _ ↦ norm_sum_le _ _
    _ = ∑ d ∈ q.divisors, ∑ u : (ZMod q)ˣ, ‖(μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
          if u ∈ kerSet q (q / d) then 1 else 0‖ := sum_comm
    _ ≤ ∑ d ∈ q.divisors, (1 : ℝ) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hc : (0 : ℝ) < (kerSet q (q / d)).card := by
          exact_mod_cast card_kerSet_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
        calc ∑ u : (ZMod q)ˣ, ‖(μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
              if u ∈ kerSet q (q / d) then 1 else 0‖
            = ∑ u ∈ kerSet q (q / d), ‖(μ d : ℂ)‖ / ((kerSet q (q / d)).card : ℝ) := by
              rw [← sum_filter_add_sum_filter_not univ (· ∈ kerSet q (q / d))]
              rw [show univ.filter (· ∈ kerSet q (q / d)) = kerSet q (q / d) by ext; simp]
              rw [sum_eq_zero (s := univ.filter _) fun u hu ↦ by
                rw [mem_filter] at hu; simp [hu.2], add_zero]
              refine sum_congr rfl fun u hu ↦ ?_
              rw [if_pos hu, mul_one, norm_div, Complex.norm_natCast]
          _ = ‖(μ d : ℂ)‖ := by
              rw [sum_const, nsmul_eq_mul]; field_simp
          _ ≤ 1 := hμ
    _ = q.divisors.card := by simp
