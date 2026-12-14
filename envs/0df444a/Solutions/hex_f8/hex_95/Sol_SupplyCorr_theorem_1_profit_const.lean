-- Prove2me | solution 1 for SupplyCorr.theorem_1_profit_const
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:36.770504+00:00
-- url     : https://prove2.me/submissions/62f967d4-dc39-47bc-a5c9-5044da7a74df

import Mathlib
import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model

open Matrix SupplyCorr

theorem solution {N : ℕ} (y : (Fin N → ℝ) → Set (Fin N → ℝ))
    (hsup : LawOfSupply y) (hhom : IsHomogeneousZero y) :
    ∀ (p z z' : Fin N → ℝ), z ∈ y p → z' ∈ y p → p ⬝ᵥ z = p ⬝ᵥ z' := by
  intro p z z' hz hz'
  have hdouble : y (p + p) = y p := by
    simpa only [two_smul ℝ p] using hhom p 2 (by norm_num)
  have hle (a b : Fin N → ℝ) (ha : a ∈ y p) (hb : b ∈ y p) :
      p ⬝ᵥ a ≤ p ⬝ᵥ b := by
    have h := hsup (p + p) p b a (by rwa [hdouble]) ha
    rwa [add_sub_cancel_right, dotProduct_sub, sub_nonneg] at h
  exact le_antisymm (hle z z' hz hz') (hle z' z hz' hz)
