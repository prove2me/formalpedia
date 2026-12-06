-- Prove2me | solution 1 for ssc_d1_hermite_integer_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:35.537215+00:00
-- url     : https://prove2.me/submissions/418e05c8-3d85-439b-95ff-08fb3f1b98ef

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery
import Theorems.hex_59.hex_f2.Thm_ssc_d1_hermite_scaled_subset
import Theorems.hex_11.hex_40.Thm_ssc_d1_hermite_accumulator_bits
import Mathlib.Tactic.Positivity
open Ssc Ssc.D1 Ssc.D1.RationalJet

theorem solution {a : ℕ} (b : Grid a) (u M p : ℕ) (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t)) :
    let A := activeTerms (a:=a) u ((3*M+u-1)/u)
    let D := sharedDen a u M
    recover u M p (centeredGridRep b) data=rationalResidue p ((subtotal b u M p data A:ℚ)/D) := by
  let A := activeTerms (a:=a) u ((3*M+u-1)/u)
  let D := sharedDen a u M
  have nonzero : (D:ℚ)≠0 := by dsimp [D,sharedDen]; positivity
  have eq := (ssc_d1_hermite_scaled_subset b u M p data A).1
  have num : (subtotal b u M p data A:ℚ)/D=A.sum (fun x=>gridTerm b u M p data x.1 x.2.val) :=
    (div_eq_iff nonzero).2 eq
  change recover u M p (centeredGridRep b) data=rationalResidue p ((subtotal b u M p data A:ℚ)/D)
  rw [num]
  exact (ssc_d1_hermite_accumulator_bits b u M p data).2
