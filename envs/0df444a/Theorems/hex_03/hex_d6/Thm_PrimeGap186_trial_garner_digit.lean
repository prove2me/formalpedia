-- Prove2me | Theorems.hex_03.hex_d6.Thm_PrimeGap186_trial_garner_digit
-- name    : PrimeGap186.trial_garner_digit
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:38:26.371449+00:00
-- url     : https://prove2.me/theorems/03d67803-6d13-5ca0-a311-b486d3369654
-- title:
--   Garner digit elimination and reverse reconstruction
-- statement:
--   For one target modulus, process any list of earlier radices, digits and modular inverse constants. Subtract the earlier digit after at most one reduction and multiply by the inverse at each step. If d represents the result, reverse mixed-radix reconstruction starting from d plus any multiple of the target modulus restores the initial residue.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_garner_digit (p d t : ℕ) (x : ZMod p) (L : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ L, e.2.1 < 2*p ∧ e.1*e.2.2 ≡ 1 [MOD p])
    (hd : (d : ZMod p) = L.foldl (fun y e =>
      (y - (↑(if e.2.1 < p then e.2.1 else e.2.1-p) : ZMod p)) * (e.2.2 : ZMod p)) x) :
    (↑(L.foldr (fun e v => v*e.1+e.2.1) (t*p+d)) : ZMod p) = x := by sorry

end PrimeGap186
