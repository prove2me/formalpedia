-- Prove2me | solution 1 for AutobidShopping.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:35:23.43684+00:00
-- url     : https://prove2.me/submissions/e1ddad2c-f300-475a-9bd5-d8b6c58dbcaa

import Theorems.hex_1d.hex_ee.Thm_AutobidShopping_lemma_3
import Theorems.hex_3a.hex_83.Thm_AutobidShopping_lemma_4
import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets

open AutobidShopping Filter Topology
theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (M : Mechanism) (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    ∃ aopt : Alloc n m, welfare v c aopt = optWelfare v c ∧
      ∑ k : Fin K, (c k - ctr c ((k : ℕ) + 1)) *
          ∑ x ∈ topSet aopt ((k : ℕ) + 1) \ topSet a ((k : ℕ) + 1), v x ≤
        revenue M c (uniformBids α v) a := by
  cases M with
  | GSP => exact lemma_3 v c hI α hα a ha
  | VCG => exact lemma_4 v c hI α hα a ha
