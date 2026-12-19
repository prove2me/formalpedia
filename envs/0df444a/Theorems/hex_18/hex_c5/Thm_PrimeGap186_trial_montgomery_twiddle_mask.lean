-- Prove2me | Theorems.hex_18.hex_c5.Thm_PrimeGap186_trial_montgomery_twiddle_mask
-- name    : PrimeGap186.trial_montgomery_twiddle_mask
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:32:17.204855+00:00
-- url     : https://prove2.me/theorems/18c5f875-acc1-5ae1-8061-d649f40a2af3
-- title:
--   Scaled power table and masked inverse lookup at length 262144
-- statement:
--   For a positive modulus and a root x of unity of order dividing 2^18 with inverse y, the table seeded by 2^64 modulo p and iterated by modular multiplication stores scaled forward powers. The low 18 bits of 2^32 minus the index select scaled inverse powers for every valid index.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_montgomery_twiddle_mask (p x : ℕ) (hp : 0 < p) (y : ZMod p)
    (hx : (x : ZMod p)^(2^18 : ℕ) = 1) (hy : (x : ZMod p)*y = 1) :
    let tw : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2^64%p) (fun _ z => z*x%p)
    ∀ i : ℕ, i < 2^18 →
      let j : ℕ := (2^32-i) &&& (2^18-1)
      tw i < p ∧ (Nat.cast (tw i) : ZMod p) = (2^64 : ZMod p)*(x : ZMod p)^i ∧
      j < 2^18 ∧ (Nat.cast (tw j) : ZMod p) = (2^64 : ZMod p)*y^i := by sorry

end PrimeGap186
