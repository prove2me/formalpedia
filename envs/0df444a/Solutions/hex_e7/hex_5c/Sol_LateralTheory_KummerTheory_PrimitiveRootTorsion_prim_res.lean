-- Prove2me | solution 1 for LateralTheory.KummerTheory.PrimitiveRootTorsion.prim_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:44.216986+00:00
-- url     : https://prove2.me/submissions/123aa925-5503-4120-a44f-6be6c724d241

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
import Theorems.hex_5f.hex_c8.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_aeval_cyc
import Theorems.hex_de.hex_1f.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_neZero_res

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
theorem _root_.solution (hq : IsUnit (q : B)) (ζ : Prim q B) : IsPrimitiveRoot (residue B ζ.1) q := by
  have := neZero_res hq
  rw [← isRoot_cyclotomic_iff, IsRoot, ← aeval_cyc]
  have e := Polynomial.aeval_algHom_apply (residue B).toIntAlgHom ζ.1 (cyclotomic q ℤ)
  rw [ζ.2.2, map_zero] at e
  exact e
end LateralTheory.KummerTheory.PrimitiveRootTorsion
