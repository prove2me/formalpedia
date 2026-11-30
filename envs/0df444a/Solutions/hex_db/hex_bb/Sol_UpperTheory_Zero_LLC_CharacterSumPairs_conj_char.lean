-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.conj_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:36:24.065801+00:00
-- url     : https://prove2.me/submissions/0ed913fb-7c06-474d-9536-ce4e54f5dc5e

import Mathlib
import Definitions.hex_db.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumChar
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
import Theorems.hex_5a.hex_db.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_norm_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ComplexConjugate
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
variable {G : Type} [CommGroup G] [Fintype G]
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (χ : G →* ℂˣ) (z : G) : conj ((χ z : ℂˣ) : ℂ) = (((χ⁻¹) z : ℂˣ) : ℂ) := by
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Complex.inv_eq_conj (norm_char χ z)]
end UpperTheory.Zero.LLC.CharacterSumPairs
