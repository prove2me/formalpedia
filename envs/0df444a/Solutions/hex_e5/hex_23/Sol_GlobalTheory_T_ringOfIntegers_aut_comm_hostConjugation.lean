-- Prove2me | solution 1 for GlobalTheory.T.ringOfIntegers_aut_comm_hostConjugation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:25:02.66069+00:00
-- url     : https://prove2.me/submissions/38a5e708-920b-4f66-82a0-f8620b51bdc4

import Mathlib
import Definitions.hex_f6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersAutCommHostConjugation
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersAutCommHostConjugationStatement
import Theorems.hex_38.hex_b0.Thm_GlobalTheory_ringOfIntegers_equiv_bar_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (τ : 𝓞 E ≃+* 𝓞 E) (a : 𝓞 E), τ (H.bar a) = H.bar (τ a) := by
  first | exact @GlobalTheory.ringOfIntegers_equiv_bar_comm | exact GlobalTheory.ringOfIntegers_equiv_bar_comm | (intros; apply GlobalTheory.ringOfIntegers_equiv_bar_comm <;> assumption)
end _root_.GlobalTheory.T
