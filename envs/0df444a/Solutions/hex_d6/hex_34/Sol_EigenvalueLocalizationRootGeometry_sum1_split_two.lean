-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sum1_split_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:06:41.161348+00:00
-- url     : https://prove2.me/submissions/f9016c92-4d3f-4898-bd51-5259ed6485eb

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_38.hex_b5.Thm_EigenvalueLocalizationRootGeometry_sum1_congr
import Theorems.hex_9f.hex_83.Thm_EigenvalueLocalizationRootGeometry_sum1_split_one

open EigenvalueLocalizationRootGeometry

theorem solution (f : Nat → Int) (p q : Nat) (hpq : p ≠ q) :
    ∀ n : Nat, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n →
      sum1 f n = f p + f q + sum1 (fun i => if i = p ∨ i = q then 0 else f i) n := by
  intro n hp1 hpN hq1 hqN
  have h1 := sum1_split_one f p n hp1 hpN
  let g : Nat → Int := fun i => if i = p then 0 else f i
  have h2 := sum1_split_one g q n hq1 hqN
  have hgp : g q = f q := by simp [g, hpq.symm]
  have hcg : sum1 (fun i => if i = q then 0 else g i) n
      = sum1 (fun i => if i = p ∨ i = q then 0 else f i) n :=
    sum1_congr n (fun i _ _ => by
      simp only [g]
      by_cases h1i : i = p <;> by_cases h2i : i = q <;> simp [h1i, h2i])
  rw [h1]
  change f p + sum1 g n = _
  rw [h2, hgp, hcg]
  omega
