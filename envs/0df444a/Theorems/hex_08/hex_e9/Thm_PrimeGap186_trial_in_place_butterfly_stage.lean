-- Prove2me | Theorems.hex_08.hex_e9.Thm_PrimeGap186_trial_in_place_butterfly_stage
-- name    : PrimeGap186.trial_in_place_butterfly_stage
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:28:44.346033+00:00
-- url     : https://prove2.me/theorems/08e95253-e63c-52a3-9632-7cfeec81c442
-- title:
--   Disjoint writes in a flattened in-place butterfly stage
-- statement:
--   A stage processes pairs d places apart in consecutive blocks of length 2d. For any positive d, any number of processed pairs and any pair operation, the two outputs of every processed pair depend only on its original two inputs.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_in_place_butterfly_stage {R : Type} (d count : ℕ) (hd : 0 < d)
    (op : ℕ → R → R → R × R) (a : ℕ → R) :
    let pos := fun k : ℕ => 2*d*(k/d)+k%d
    let write := fun (z : ℕ → R) (k : ℕ) =>
      let p := pos k
      let v := op (k%d) (z p) (z (p+d))
      fun i => if i = p then v.1 else if i = p+d then v.2 else z i
    let out := (List.range count).foldl write a
    ∀ b j : ℕ, j < d → d*b+j < count →
      let p := 2*d*b+j
      (out p, out (p+d)) = op j (a p) (a (p+d)) := by sorry

end PrimeGap186
