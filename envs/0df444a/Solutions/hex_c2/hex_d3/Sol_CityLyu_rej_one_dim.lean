-- Prove2me | solution 1 for CityLyu.rej_one_dim
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:19.299566+00:00
-- url     : https://prove2.me/submissions/1efa49e9-9363-4175-bb66-3b5be6f4155c

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

theorem solution (B β : ℕ) (hβ : β ≤ B) (v : ℤ) (hv : |v| ≤ (β : ℤ)) :
    (∀ t : ℤ, |t| ≤ (B : ℤ) - β →
        CityLyu.prob (Finset.Icc (-(B : ℤ)) B) (fun y => y + v = t) = 1 / (2 * (B : ℚ) + 1)) ∧
      CityLyu.prob (Finset.Icc (-(B : ℤ)) B) (fun y => |y + v| ≤ (B : ℤ) - β)
        = CityLyu.accRate B β := by
  have hB : (0 : ℚ) < 2 * (B : ℚ) + 1 := by positivity
  have hcardI : ((Finset.Icc (-(B : ℤ)) B).card : ℚ) = 2 * (B : ℚ) + 1 := by
    rw [Int.card_Icc]
    have h : (((B : ℤ) + 1 - -(B : ℤ)).toNat : ℤ) = 2 * (B : ℤ) + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this ⊢
    simpa using this
  have hv' := abs_le.mp hv
  constructor
  · intro t ht
    have ht' := abs_le.mp ht
    unfold CityLyu.prob
    have : (Finset.Icc (-(B : ℤ)) B).filter (fun y => y + v = t) = {t - v} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; linarith
      · intro h; subst h; refine ⟨⟨by linarith [ht'.1, hv'.2], by linarith [ht'.2, hv'.1]⟩, by ring⟩
    rw [this, hcardI]; simp
  · unfold CityLyu.prob CityLyu.accRate
    have : (Finset.Icc (-(B : ℤ)) B).filter (fun y => |y + v| ≤ (B : ℤ) - β)
        = Finset.Icc (-((B : ℤ) - β) - v) ((B : ℤ) - β - v) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Icc, abs_le]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have : (β : ℤ) ≤ B := by exact_mod_cast hβ
        exact ⟨⟨by linarith [hv'.2], by linarith [hv'.1]⟩, by linarith, by linarith⟩
    rw [this, hcardI, Int.card_Icc]
    have hβ' : (β : ℤ) ≤ B := by exact_mod_cast hβ
    have h : ((((B : ℤ) - β - v) + 1 - (-((B : ℤ) - β) - v)).toNat : ℤ) = 2 * ((B : ℤ) - β) + 1 := by
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    have h2 := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at h2
    rw [show (((((B : ℤ) - β - v) + 1 - (-((B : ℤ) - β) - v)).toNat : ℕ) : ℚ) = 2 * ((B : ℚ) - β) + 1 from by
      simpa using h2]
