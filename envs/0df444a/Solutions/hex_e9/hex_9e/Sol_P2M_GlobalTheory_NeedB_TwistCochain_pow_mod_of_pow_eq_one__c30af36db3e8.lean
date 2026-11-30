-- Prove2me | solution 1 for P2M_GlobalTheory_NeedB_TwistCochain_pow_mod_of_pow_eq_one__c30af36db3e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:16:40.90809+00:00
-- url     : https://prove2.me/submissions/44b8347f-83ac-41e5-a6ec-046e27b7d23a

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_d6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacterStatement
import Definitions.hex_cd.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90LocallyConstantCocycleStatement
import Definitions.hex_de.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCoboundaryTwistCochain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.TwistCochain
namespace GlobalTheory.NeedB.TwistCochain
theorem _root_.solution {Ω : Type} [Field Ω] {N : ℕ} {ζ : Ω} (hN : ζ ^ N = 1) (n : ℕ) :
    ζ ^ (n % N) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hN, one_pow, one_mul]
end GlobalTheory.NeedB.TwistCochain
