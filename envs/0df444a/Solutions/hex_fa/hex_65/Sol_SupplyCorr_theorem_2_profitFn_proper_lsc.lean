-- Prove2me | solution 1 for SupplyCorr.theorem_2_profitFn_proper_lsc
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:45:01.14177+00:00
-- url     : https://prove2.me/submissions/b48bea0a-0b5a-44bf-9f19-66983d75860f

import Mathlib
import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model
import Definitions.hex_b7.hex_50.Def_RockafellarMaxMono_Shared_ProperConvex

open Matrix

open SupplyCorr

/-- Upper-bound property of the supremum: each term `p ⬝ᵥ z` with `z ∈ Y` lies below the
profit function at `p`. -/
private theorem coe_dot_le_profitFn {N : ℕ} (Y : Set (Fin N → ℝ)) (p z : Fin N → ℝ)
    (hz : z ∈ Y) : ((p ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Y p :=
  le_iSup₂ (f := fun (z : Fin N → ℝ) (_ : z ∈ Y) => ((p ⬝ᵥ z : ℝ) : EReal)) z hz

/-- Least-upper-bound property of the supremum: a common upper bound of all the terms
`p ⬝ᵥ z` with `z ∈ Y` is an upper bound of the profit function at `p`. -/
private theorem profitFn_le {N : ℕ} (Y : Set (Fin N → ℝ)) (p : Fin N → ℝ) (c : EReal)
    (h : ∀ z ∈ Y, ((p ⬝ᵥ z : ℝ) : EReal) ≤ c) : profitFn Y p ≤ c :=
  iSup₂_le h

theorem solution {N : ℕ} (Y : Set (Fin N → ℝ)) (hne : Y.Nonempty) :
    RockafellarMaxMono.Shared.ProperConvex (profitFn Y) ∧
      LowerSemicontinuous (profitFn Y) := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- Step 1: the value `⊥` is never taken, since `p ⬝ᵥ z₀ ≤ π p` and `p ⬝ᵥ z₀` is real.
    intro p hp
    have h1 : ((p ⬝ᵥ z₀ : ℝ) : EReal) ≤ profitFn Y p := coe_dot_le_profitFn Y p z₀ hz₀
    rw [hp] at h1
    exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
  · -- Step 2: the value at `0` is not `⊤`, since every term `0 ⬝ᵥ z` is `0`.
    refine ⟨0, ?_⟩
    have h1 : profitFn Y 0 ≤ 0 := by
      refine profitFn_le Y 0 0 ?_
      intro z _
      rw [zero_dotProduct, EReal.coe_zero]
    intro h
    rw [h, top_le_iff] at h1
    exact EReal.zero_ne_top h1
  · -- Step 3: the convexity inequality, termwise and then for the supremum.
    intro x y t ht0 ht1
    refine profitFn_le Y _ _ ?_
    intro z hz
    have hx : ((x ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Y x := coe_dot_le_profitFn Y x z hz
    have hy : ((y ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Y y := coe_dot_le_profitFn Y y z hz
    have heq : ((1 - t) • x + t • y) ⬝ᵥ z = (1 - t) * (x ⬝ᵥ z) + t * (y ⬝ᵥ z) := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1t : (0 : EReal) ≤ ((1 - t : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (sub_nonneg.mpr ht1.le)
    have ht : (0 : EReal) ≤ ((t : ℝ) : EReal) := EReal.coe_nonneg.mpr ht0.le
    rw [heq, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx h1t) (mul_le_mul_of_nonneg_left hy ht)
  · -- Step 4: lower semicontinuity, as a supremum of continuous functions.
    have hterm : ∀ z ∈ Y, LowerSemicontinuous fun p : Fin N → ℝ => ((p ⬝ᵥ z : ℝ) : EReal) := by
      intro z _
      exact (continuous_coe_real_ereal.comp
        (continuous_id.dotProduct continuous_const)).lowerSemicontinuous
    have hsup : LowerSemicontinuous fun p : Fin N → ℝ => ⨆ z ∈ Y, ((p ⬝ᵥ z : ℝ) : EReal) :=
      lowerSemicontinuous_biSup hterm
    exact hsup
