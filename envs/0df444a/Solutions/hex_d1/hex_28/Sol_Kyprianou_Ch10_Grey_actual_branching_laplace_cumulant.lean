-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_branching_laplace_cumulant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:17:34.228673+00:00
-- url     : https://prove2.me/submissions/436f08b8-cd81-449f-a6ce-e74bb96b7336

import Mathlib.Data.NNReal.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Theorems.hex_af.hex_d2.Thm_Kyprianou_Ch10_Grey_population_positive_laplace_all_times
import Theorems.hex_18.hex_bb.Thm_Kyprianou_Ch10_Grey_branching_laplace_multiplicative

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

private theorem nonnegative_additive_initial_mass (f : ℝ≥0 → ℝ) (hadd : ∀ x y, f (x+y) = f x + f y)
    (hpos : ∀ x, 0 ≤ f x) (x : ℝ≥0) : f x = (x : ℝ) * f 1 := by
  have hmono : Monotone f := by
    intro a b hab
    rw [← add_tsub_cancel_of_le hab, hadd]
    linarith [hpos (b-a)]
  have hzero : f 0 = 0 := by
    have H := hadd 0 0
    simp only [zero_add] at H
    linarith
  have hnat (n : ℕ) (y : ℝ≥0) : f (n*y) = n*f y := by
    induction n with
    | zero => simpa using hzero
    | succ n ih => simp [Nat.cast_succ, add_mul, hadd, ih]
  by_contra hne
  have H : ∀ n : ℕ, (n : ℝ) * |f x - (x : ℝ)*f 1| ≤ f 1 := by
    intro n
    let q : ℝ≥0 := n*x
    let k : ℕ := ⌊(q : ℝ)⌋₊
    have hk : (k : ℝ) ≤ (q : ℝ) := Nat.floor_le q.coe_nonneg
    have hk' : (q : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have A := hmono (show (k : ℝ≥0) ≤ q by exact_mod_cast hk)
    have B := hmono (show q ≤ ((k+1 : ℕ) : ℝ≥0) by
      exact_mod_cast (show (q : ℝ) ≤ ((k+1 : ℕ) : ℝ) by simpa using hk'.le))
    have hx' : f q = n*f x := hnat n x
    have hf' (m : ℕ) : f (m : ℝ≥0) = m*f 1 := by simpa using hnat m 1
    rw [hf', hx'] at A
    rw [hf', hx', Nat.cast_succ] at B
    have C := mul_le_mul_of_nonneg_right hk (hpos 1)
    have D := mul_le_mul_of_nonneg_right hk'.le (hpos 1)
    simp only [q,NNReal.coe_mul,NNReal.coe_natCast] at C D
    rw [show (n : ℝ) * |f x - (x : ℝ)*f 1| = |(n : ℝ) * (f x - (x : ℝ)*f 1)| by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], abs_le]
    constructor <;> nlinarith only [A, B, C, D]
  have hd : 0 < |f x - (x : ℝ)*f 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / |f x - (x : ℝ)*f 1|)
  exact (not_lt_of_ge (H n)) ((div_lt_iff₀ hd).mp hn)

private theorem multiplicative_laplace_positive_initial_mass (f : Time → Mass) (hmul : ∀ x y, f (x+y) = f x * f y)
    (h₁ : f 1 ≠ 0) (x : Time) : f x ≠ 0 := by
  have hnz : ∀ n : ℕ, f ((n+1 : ℕ) : Time) ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      rw [Nat.cast_succ, hmul]
      exact mul_ne_zero ih h₁
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hx : x ≤ ((n+1 : ℕ) : Time) :=
    hn.le.trans (by exact_mod_cast Nat.le_succ n)
  intro hz
  apply hnz n
  rw [← add_tsub_cancel_of_le hx, hmul, hz, zero_mul]

private theorem exponential_affine_initial_mass (f : Time → Mass) (hmul : ∀ x y, f (x+y) = f x * f y)
    (h₁ : f 1 ≠ 0) (hb : ∀ x, f x ≤ 1) (x : Time) :
    f x = expNegMass (Real.toNNReal (-Real.log (f 1).toReal)) (x : Mass) := by
  have hfin (y : Time) : f y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hb y)
  have hpos (y : Time) : 0 < (f y).toReal :=
    ENNReal.toReal_pos (multiplicative_laplace_positive_initial_mass f hmul h₁ y) (hfin y)
  let g (y : Time) : ℝ := -Real.log (f y).toReal
  have hg (y : Time) : 0 ≤ g y := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (hpos y).le
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb y)
  have ha (u v : Time) : g (u+v) = g u + g v := by
    simp only [g, hmul, ENNReal.toReal_mul,
      Real.log_mul (hpos u).ne' (hpos v).ne', neg_add]
  have hx := nonnegative_additive_initial_mass g ha hg x
  rw [expNegMass, if_neg ENNReal.coe_ne_top, ENNReal.coe_toReal,
    Real.coe_toNNReal (g 1) (hg 1), mul_comm, ← hx, show -g x = Real.log (f x).toReal by simp [g],
    Real.exp_log (hpos x), ENNReal.ofReal_toReal (hfin x)]

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hC : HasCadlagPaths Y) :
    HasCumulant Y (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) := by
  intro x t θ
  apply exponential_affine_initial_mass (fun y => laplace Y y t θ)
    (branching_laplace_multiplicative Y hB t θ)
    (population_positive_laplace_all_times Y hB hM hC t 1 θ).ne'
  intro y
  letI := Y.probability y
  unfold laplace
  calc
    _ ≤ ∫⁻ _ : Ω, (1 : Mass) ∂Y.law y := by
      apply lintegral_mono
      intro w
      change expNegMass θ (Y.process t w) ≤ 1
      unfold expNegMass
      split
      · exact zero_le_one
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))
    _ = _ := by simp
