-- Prove2me | solution 1 for LateralTheory.KummerTheory.PrimitiveRootTorsion.idx_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:43:38.618605+00:00
-- url     : https://prove2.me/submissions/1c3de4bc-5f59-4787-acf9-19fcec663560

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
import Theorems.hex_52.hex_34.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_prim_pow
import Theorems.hex_a2.hex_1c.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_pow_mod_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PrimitiveRootTorsion
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] [IsLocalRing B]
namespace LateralTheory.KummerTheory.PrimitiveRootTorsion
theorem _root_.solution {ζ0 ζ ξ : Prim q B} {a b : (ZMod q)ˣ} (hb : ζ.1 = ζ0.1 ^ (b : ZMod q).val)
    (ha : ξ.1 = ζ.1 ^ (a : ZMod q).val) : ξ.1 = ζ0.1 ^ ((a * b : (ZMod q)ˣ) : ZMod q).val := by
  rw [Units.val_mul, ZMod.val_mul, ← pow_mod_q (prim_pow ζ0), ha, hb, ← pow_mul, mul_comm]
end LateralTheory.KummerTheory.PrimitiveRootTorsion
