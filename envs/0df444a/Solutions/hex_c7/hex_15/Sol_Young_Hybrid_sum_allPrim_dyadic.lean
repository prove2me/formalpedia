-- Prove2me | solution 1 for Young.Hybrid.sum_allPrim_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:10.27893+00:00
-- url     : https://prove2.me/submissions/3eb3a867-63a1-4239-84e2-ca7e1d014f5a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_3b.hex_0b.Thm_Young_Hybrid_mem_primFam
import Theorems.hex_d0.hex_80.Thm_Young_Hybrid_two_pow_div_lt_of_clog
import Mathlib

/-!
# Bounding the shifted integral `S'_{≤Y}` (blueprint, Prop. 5.3)

* `sum_allPrim_dyadic`: a sum over primitive characters of conductor `c ≤ M`, `(c, ℓ) = 1`,
  splits into the dyadic families `primFam (2^j) ℓ`, `j ≤ ⌈log₂ M⌉`.
* `norm_piece_le`: each `(r, S)`-piece of `H(y)` is bounded by `norm_family_le` and the
  `Δ`-bounds at `(2^j, rk, U, N)`.
* `norm_shiftH_le`: the pointwise bound for `H(y)`, uniform in `y`.
* `div_totient_le_rpow`, `norm_kappa_le`, `clog_add_one_le`, `sum_r_le`: the counting bounds
  (`n/φ(n) ≪ n^ε`, `|κ| ≪ Q^ε Y^{2ε}`, `log ≪ M^ε`, smooth `r` cost `(Yk)^{3ε}`).
* `norm_smallShift_le`: **the shifted integral is acceptable**,
  `|S'_{≤Y}| ≪ Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²` when `Δ(2^j, rk, U, N) ≤ D` for all
  `k`-smooth `r ≤ Y`, `2^j ≤ 2Y/r` and `U ∈ {T/2, T, 2T}`. In the application `Y ≍ N/(QkT)` up
  to `(QkTN)^{O(ε)}`, so `R²ℓU ≤ 8Y²kT` is the `Δ'` constraint at `N/(kQT)` up to the window.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **Dyadic decomposition** of a sum over primitive characters with `c ≤ M ≤ B`, `(c, ℓ) = 1`. -/
theorem solution {B M ℓ : ℕ} (hMB : M ≤ B) (f : (Σ j : ℕ, DirichletCharacter ℂ j) → ℂ)
    (hf : ∀ x, f x ≠ 0 → x.1 ≤ M ∧ Nat.Coprime x.1 ℓ) :
    ∑ x ∈ allPrim B, f x = ∑ j ∈ range (Nat.clog 2 M + 1), ∑ x ∈ primFam (2 ^ j) ℓ, f x := by
  classical
  rw [← sum_filter_of_ne (p := fun x ↦ x.1 ≤ M ∧ Nat.Coprime x.1 ℓ) fun x _ h ↦ hf x h]
  have hR : ∀ j, ∑ x ∈ primFam (2 ^ j) ℓ, f x =
      ∑ x ∈ (primFam (2 ^ j) ℓ).filter (fun x ↦ x.1 ≤ M), f x := fun j ↦
    (sum_filter_of_ne fun x _ h ↦ (hf x h).1).symm
  simp_rw [hR]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_filter, mem_biUnion, mem_range, mem_allPrim, mem_primFam]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, hp⟩, hM, hcop⟩
      refine ⟨Nat.clog 2 x.1, Nat.lt_succ_of_le (Nat.clog_mono_right 2 hM), ⟨⟨h1, ?_,
        two_pow_div_lt_of_clog h1, hcop⟩, hp⟩, hM⟩
      refine Nat.le_floor ?_
      exact_mod_cast Nat.le_pow_clog (b := 2) (by norm_num) x.1
    · rintro ⟨j, -, ⟨⟨h1, -, -, hcop⟩, hp⟩, hM⟩
      exact ⟨⟨⟨h1, hM.trans hMB⟩, hp⟩, hM, hcop⟩
  · intro i _ j _ hij
    refine disjoint_left.2 fun x hxi hxj ↦ ?_
    simp only [mem_filter, mem_primFam] at hxi hxj
    obtain ⟨⟨⟨-, hi1, hi2, -⟩, -⟩, -⟩ := hxi
    obtain ⟨⟨⟨-, hj1, hj2, -⟩, -⟩, -⟩ := hxj
    have hi1' : (x.1 : ℝ) ≤ 2 ^ i := (Nat.cast_le.2 hi1).trans (Nat.floor_le (by positivity))
    have hj1' : (x.1 : ℝ) ≤ 2 ^ j := (Nat.cast_le.2 hj1).trans (Nat.floor_le (by positivity))
    rcases lt_or_gt_of_ne hij with h | h
    · have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      linarith
    · have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      linarith
