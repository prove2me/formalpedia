-- Prove2me | solution 1 for MMSAuditStability.evalColsSum_pos_of_posCols
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:35:09.175082+00:00
-- url     : https://prove2.me/submissions/d8548562-7213-4c31-b2a3-7fefeda39089

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_e0.hex_9d.Thm_MMSAuditStability_int_pow_nonneg
import Theorems.hex_41.hex_17.Thm_MMSAuditStability_int_pow_pos

open MMSAuditStability

theorem solution (x y aw bw : Int) (dw : Nat) (M : BPoly) (k m : Nat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) (hm : 0 < m)
    (hcol : ∀ i, k ≤ i → i < k + m → 0 < evalHomSubst aw bw dw (getCol i M)) :
    0 < evalColsSum x y aw bw dw M k m := by
  induction m generalizing k with
  | zero => cases hm
  | succ s ih =>
    unfold evalColsSum
    have hc : 0 < evalHomSubst aw bw dw (getCol k M) := hcol k (Nat.le_refl k) (by omega)
    cases s with
    | zero =>
      simp only [evalColsSum, Int.pow_zero]
      rw [Int.mul_one, Int.mul_zero]; omega
    | succ s' =>
      have hsub : 0 < evalColsSum x y aw bw dw M (k + 1) (s' + 1) :=
        ih (k + 1) (by omega) (fun i hi1 hi2 => hcol i (by omega) (by omega))
      have h1 : 0 ≤ evalHomSubst aw bw dw (getCol k M) * (y ^ (s' + 1)) :=
        Int.mul_nonneg (by omega) (int_pow_nonneg y hy _)
      have h2 : 0 ≤ x * evalColsSum x y aw bw dw M (k + 1) (s' + 1) :=
        Int.mul_nonneg hx (by omega)
      cases hx0 : decide (0 < x) with
      | true =>
        have hxp : 0 < x := of_decide_eq_true hx0
        have h2p : 0 < x * evalColsSum x y aw bw dw M (k + 1) (s' + 1) := Int.mul_pos hxp hsub
        omega
      | false =>
        have hyp : 0 < y := by have : ¬ (0 < x) := of_decide_eq_false hx0; omega
        have h1p : 0 < evalHomSubst aw bw dw (getCol k M) * (y ^ (s' + 1)) :=
          Int.mul_pos hc (int_pow_pos y hyp _)
        omega
