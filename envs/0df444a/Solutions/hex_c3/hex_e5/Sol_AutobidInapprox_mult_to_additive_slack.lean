-- Prove2me | solution 1 for AutobidInapprox.mult_to_additive_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:31:00.644318+00:00
-- url     : https://prove2.me/submissions/6c28d265-8bce-4be5-9ba5-d4122de331ef

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : N → ℝ) (x : N → S → ℝ) (β B : ℝ) (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T)
    (hm : ∀ i, 1 ≤ m i ∧ m i ≤ I.M) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (htop : ∀ i j, 0 < x i j → I.IsTopBid m i j) (hfull : ∀ j, ∑ i, x i j = 1)
    (hros : ∀ i, (1 - β) * ∑ j, x i j * I.highestOther m i j ≤ ∑ j, x i j * I.val i j)
    (hB : ∀ i, ∑ j, x i j * I.highestOther m i j ≤ B) :
    I.IsSecondPriceSeq T (β * B) (fun _ => m) (fun _ => x) := by
  refine ⟨hT, fun t _ => ⟨hm, hx, htop, hfull⟩, fun i => ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  simp only [Finset.sum_const, nsmul_eq_mul, hcard]
  have e : ∀ a : ℝ, 1 / (T : ℝ) * (T * a) = a := by intro a; field_simp
  rw [e, e]
  have := hros i
  have := hB i
  nlinarith
