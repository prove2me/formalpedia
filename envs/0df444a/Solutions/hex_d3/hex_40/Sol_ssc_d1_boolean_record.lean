-- Prove2me | solution 1 for ssc_d1_boolean_record
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:09.365425+00:00
-- url     : https://prove2.me/submissions/11192353-6321-401f-b515-2ebc52a6a85b

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift
import Theorems.hex_78.hex_be.Thm_ssc_d1_boolean_value
import Mathlib.Data.ZMod.Basic
private theorem readWord (p z : ℕ) (hz : z < 2^p) :
    Ssc.bitsValue ((List.finRange p).map (fun b => z.testBit b.val)) = z := by
  induction p generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    simp [this, Ssc.bitsValue]
  | succ p ih =>
    have small : z/2 < 2^p := by rw [pow_succ] at hz; omega
    rw [List.finRange_succ, List.map_cons, List.map_map]
    change (if z.testBit 0 then 1 else 0) + 2 * Ssc.bitsValue
      ((List.finRange p).map (fun b => z.testBit (b.val+1))) = z
    simp only [Nat.testBit_succ, ih _ small, Nat.testBit_zero, decide_eq_true_eq]
    split <;> omega

theorem solution {l r e : ℕ} (s prec : ℕ) (G : Ssc.Network l r e) :
    Ssc.residueAnswer prec (Ssc.contraction G)
      (Ssc.D1.record (Ssc.D1.booleanLift s prec G)
        (Ssc.D1.value (Ssc.D1.booleanLift s prec G) (Ssc.D1.booleanEntry s prec G))) := by
  rw [ssc_d1_boolean_value]
  let z := Ssc.contraction G % (2^prec)
  have hz : z < 2^prec := Nat.mod_lt _ (Nat.two_pow_pos _)
  change Ssc.residueAnswer prec _ (((List.finRange 1).flatMap (fun j =>
    (List.finRange prec).map (fun b =>
      (((Polynomial.C (Ssc.contraction G : ZMod (2^prec))).coeff j.val).val).testBit b.val))))
  simp only [show List.finRange 1 = [0] by rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Fin.val_zero, Polynomial.coeff_C_zero, ZMod.val_natCast]
  exact ⟨by simp, readWord prec z hz⟩
