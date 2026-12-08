-- Prove2me | solution 1 for CityLyu.second_key
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:21.581123+00:00
-- url     : https://prove2.me/submissions/84c5c858-c23f-4b57-af18-fa91ca608aea

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

namespace CityLyuSol
open Finset CityLyu

theorem mem_box {m : ℕ} {b : ℤ} {y : Fin m → ℤ} : y ∈ CityLyu.box m b ↔ InBox b y := by
  simp only [CityLyu.box, Fintype.mem_piFinset, Finset.mem_Icc, InBox, abs_le]

theorem card_box (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : ((CityLyu.box m b).card : ℚ) = (2 * (b : ℚ) + 1) ^ m := by
  simp only [CityLyu.box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h : ((b + 1 - -b).toNat : ℤ) = 2 * b + 1 := by
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  have h2 : (((b + 1 - -b).toNat : ℕ) : ℚ) = 2 * (b : ℚ) + 1 := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this ⊢
    simpa using this
  push_cast
  rw [h2]

theorem card_box_pos (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : (0 : ℚ) < ((CityLyu.box m b).card : ℚ) := by
  rw [card_box m b hb]
  have : (0 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  positivity

end CityLyuSol

open Finset

theorem solution {n m q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) :
    ((CityLyu.box m d).filter fun s =>
        ∀ s' ∈ CityLyu.box m d,
          A.mulVec (CityLyu.red q s') = A.mulVec (CityLyu.red q s) → s' = s).card ≤ q ^ n ∧
      CityLyu.prob (CityLyu.box m d) (fun s =>
        ∀ s' ∈ CityLyu.box m d,
          A.mulVec (CityLyu.red q s') = A.mulVec (CityLyu.red q s) → s' = s)
        ≤ (q : ℚ) ^ n / (2 * (d : ℚ) + 1) ^ m := by
  have hcard : ((CityLyu.box m d).filter fun s =>
        ∀ s' ∈ CityLyu.box m d,
          A.mulVec (CityLyu.red q s') = A.mulVec (CityLyu.red q s) → s' = s).card ≤ q ^ n := by
    have h := Finset.card_le_card_of_injOn (s := (CityLyu.box m d).filter fun s =>
        ∀ s' ∈ CityLyu.box m d,
          A.mulVec (CityLyu.red q s') = A.mulVec (CityLyu.red q s) → s' = s)
        (t := (Finset.univ : Finset (Fin n → ZMod q)))
        (fun s => A.mulVec (CityLyu.red q s)) (fun _ _ => Finset.mem_univ _)
        (by
          intro s hs s' hs' heq
          have hs := Finset.mem_coe.mp hs
          have hs' := Finset.mem_coe.mp hs'
          rw [Finset.mem_filter] at hs hs'
          exact (hs'.2 s hs.1 heq))
    simpa [Finset.card_univ, ZMod.card] using h
  refine ⟨hcard, ?_⟩
  unfold CityLyu.prob
  rw [CityLyuSol.card_box m d (by positivity)]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard
