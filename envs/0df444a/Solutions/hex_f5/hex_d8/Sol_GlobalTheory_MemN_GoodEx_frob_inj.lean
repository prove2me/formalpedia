-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.frob_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:09:40.411975+00:00
-- url     : https://prove2.me/submissions/bcd4db9e-1d2b-4e14-8e21-19019606e122

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_55.hex_98.Thm_GlobalTheory_CuspGL_exists_algHom_pow_card_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution (i : ℕ) {x y : Fbar g} (h : x ^ g ^ i = y ^ g ^ i) : x = y := by
  obtain ⟨f, hf⟩ := GlobalTheory.CuspGL.exists_algHom_pow_card_pow (F := ZMod g) i
  apply f.injective
  show f _ = f _
  rw [hf, hf, Nat.card_zmod, h]
end GlobalTheory.MemN.GoodEx
