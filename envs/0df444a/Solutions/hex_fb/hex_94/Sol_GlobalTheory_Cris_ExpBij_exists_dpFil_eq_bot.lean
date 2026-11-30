-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.exists_dpFil_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:11:02.328359+00:00
-- url     : https://prove2.me/submissions/24520998-0869-4fc9-aa6f-0c71d1ee1782

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
variable {δ}
namespace GlobalTheory.Cris.ExpBij
theorem _root_.solution (h : IsNilDP δ) : ∃ N, dpFil δ N = ⊥ := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, Ideal.span_eq_bot.2 ?_⟩
  rintro _ ⟨l, h1, h2, rfl⟩
  exact h l h1 h2
end GlobalTheory.Cris.ExpBij
