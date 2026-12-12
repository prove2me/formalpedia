-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnsonOdd_eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:20:47.871657+00:00
-- url     : https://prove2.me/submissions/f6724d58-0f97-400c-ba5d-af0dce012251

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_17.hex_e6.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_binomNat_mul_fact
import Theorems.hex_80.hex_e8.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_add
import Theorems.hex_18.hex_ba.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_fallFact
import Theorems.hex_d1.hex_fb.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_mul
import Theorems.hex_c2.hex_ea.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_scale
import Theorems.hex_5b.hex_a9.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_sub
import Theorems.hex_2d.hex_59.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_trim

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (r p0 t : Nat) :
    let p := p0 + t
    let m := 2 * p + 1
    evalPoly (johnsonOddDiffPoly r p0) (t : Int) =
      ((factNat r : Int) * (factNat r : Int)) *
        ((((binomNat p r : Int) * ((2 * (p : Int) + 1) * (3 * (p : Int) + 1)) +
           (binomNat (p + 1) r : Int) * (((p : Int) + 1) * (2 * (p : Int) + 1)) +
           (binomNat m r : Int) * (2 * (p : Int))) * (binomNat (2 * m) r : Int)) -
         (2 * ((binomNat m r : Int) * (binomNat m r : Int) * (((p : Int) + 1) * (4 * (p : Int) + 1))))) := by
  dsimp only
  unfold johnsonOddDiffPoly
  rw [evalPoly_trim, evalPoly_sub, evalPoly_scale, evalPoly_mul, evalPoly_mul, evalPoly_mul,
      evalPoly_add, evalPoly_add, evalPoly_mul, evalPoly_mul, evalPoly_mul,
      evalPoly_mul, evalPoly_mul, evalPoly_mul,
      evalPoly_fallFact, evalPoly_fallFact, evalPoly_fallFact, evalPoly_fallFact]
  have e1 : (p0 : Int) + 1 * (t : Int) = ((p0 + t : Nat) : Int) := by omega
  have e2 : ((p0 : Int) + 1) + 1 * (t : Int) = ((p0 + t + 1 : Nat) : Int) := by omega
  have e3 : (2 * (p0 : Int) + 1) + 2 * (t : Int) = ((2 * (p0 + t) + 1 : Nat) : Int) := by omega
  have e4 : (4 * (p0 : Int) + 2) + 4 * (t : Int) = ((2 * (2 * (p0 + t) + 1) : Nat) : Int) := by omega
  rw [e1, e2, e3, e4,
      ← binomNat_mul_fact (p0 + t) r, ← binomNat_mul_fact (p0 + t + 1) r,
      ← binomNat_mul_fact (2 * (p0 + t) + 1) r, ← binomNat_mul_fact (2 * (2 * (p0 + t) + 1)) r]
  simp only [evalPoly, Int.mul_zero, Int.add_zero]
  have h1 : 2 * (p0 : Int) + 1 + (t : Int) * 2 = 2 * ((p0 + t : Nat) : Int) + 1 := by omega
  have h2 : 3 * (p0 : Int) + 1 + (t : Int) * 3 = 3 * ((p0 + t : Nat) : Int) + 1 := by omega
  have h3 : (p0 : Int) + 1 + (t : Int) * 1 = ((p0 + t : Nat) : Int) + 1 := by omega
  have h4 : 2 * (p0 : Int) + (t : Int) * 2 = 2 * ((p0 + t : Nat) : Int) := by omega
  have h5 : 4 * (p0 : Int) + 1 + (t : Int) * 4 = 4 * ((p0 + t : Nat) : Int) + 1 := by omega
  rw [h1, h2, h3, h4, h5]
  generalize (factNat r : Int) = F
  generalize (binomNat (p0 + t) r : Int) = B1
  generalize (binomNat (p0 + t + 1) r : Int) = B2
  generalize (binomNat (2 * (p0 + t) + 1) r : Int) = B3
  generalize (binomNat (2 * (2 * (p0 + t) + 1)) r : Int) = B4
  generalize ((p0 + t : Nat) : Int) = P
  rw [Int.add_mul _ _ (B4 * F), Int.add_mul _ _ (B4 * F)]
  have s1 : B1 * F * ((2 * P + 1) * (3 * P + 1)) * (B4 * F) = F * F * (B1 * ((2 * P + 1) * (3 * P + 1)) * B4) := by ac_rfl
  have s2 : B2 * F * ((P + 1) * (2 * P + 1)) * (B4 * F) = F * F * (B2 * ((P + 1) * (2 * P + 1)) * B4) := by ac_rfl
  have s3 : B3 * F * (2 * P) * (B4 * F) = F * F * (B3 * (2 * P) * B4) := by ac_rfl
  have s4 : 2 * (B3 * F * (B3 * F) * ((P + 1) * (4 * P + 1))) = F * F * (2 * (B3 * B3 * ((P + 1) * (4 * P + 1)))) := by ac_rfl
  rw [s1, s2, s3, s4, ← Int.mul_add (F * F), ← Int.mul_add (F * F), ← Int.mul_sub (F * F),
      ← Int.add_mul _ _ B4, ← Int.add_mul _ _ B4]
