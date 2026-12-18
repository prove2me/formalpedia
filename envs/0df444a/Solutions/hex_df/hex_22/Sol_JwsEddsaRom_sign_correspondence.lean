-- Prove2me | solution 1 for JwsEddsaRom.sign_correspondence
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:32:33.795493+00:00
-- url     : https://prove2.me/submissions/b2948e39-67a8-4ddd-a752-bbae2c413aee

import Definitions.hex_76.hex_03.Def_JwsEddsaRom

theorem solution {A : Type} [AddCommGroup A] (B : A) (L : ℕ) [NeZero L]
    (x r e : ZMod L) :
    (Multiplicative.toAdd ((Multiplicative.ofAdd B) ^ r.val), (r + e * x).val) =
      JwsEddsa.sign JwsEddsaRom.codec B L x.val r.val (fun _ _ => e.val) := by
  simp [JwsEddsa.sign, JwsEddsa.scalarS, JwsEddsaRom.codec, ZMod.val_add, ZMod.val_mul,
    Nat.add_mod, Nat.mul_mod, toAdd_pow, toAdd_ofAdd]
