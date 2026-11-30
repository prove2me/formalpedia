-- Prove2me | solution 1 for UpperTheory.V.Stick.combFloor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:38:25.468265+00:00
-- url     : https://prove2.me/submissions/9a44bff7-bbf3-4bd5-8ae4-4a7f67f5aeeb

import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_12.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_CombFloor
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
private theorem combFloor_step (M : ℕ) [NeZero M] (k : ℕ) (t : ZMod M) :
    (k + 1) * t.val / M = k * t.val / M + carry M ((k : ZMod M) * t) (1 * t) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have key : ∀ a v : ℕ, v < M → (a + v) / M = a / M + (if M ≤ a % M + v then 1 else 0) := by
    intro a v hv
    have hr := Nat.mod_lt a hM
    conv_lhs => rw [← Nat.div_add_mod a M, add_assoc, Nat.mul_add_div hM]
    congr 1
    split_ifs with h
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  have hkt : ((k : ZMod M) * t).val = k * t.val % M := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  show _ = _ + (if M ≤ ((k : ZMod M) * t).val + (1 * t).val then 1 else 0)
  rw [hkt, one_mul, add_mul, one_mul, key _ _ (ZMod.val_lt t)]
end

set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
namespace UpperTheory.V.Stick
theorem _root_.solution :
    ∀ (M : ℕ) [NeZero M] (A : Type) [CommGroup A] (x : (ZMod M)ˣ → A),
    (∀ a b : ZMod M, ∏ t : (ZMod M)ˣ, x t ^ carry M (a * t) (b * t) = 1) →
    ∀ k : ℕ, ∏ t : (ZMod M)ˣ, x t ^ (k * (t : ZMod M).val / M) = 1 := by
  intro M _ A _ x hx k
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [combFloor_step M k, pow_add]
    rw [Finset.prod_mul_distrib, ih, hx, one_mul]
end UpperTheory.V.Stick
