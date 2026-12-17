-- Prove2me | Theorems.hex_38.hex_b0.Thm_GlobalTheory_ringOfIntegers_equiv_bar_comm
-- name    : GlobalTheory.ringOfIntegers_equiv_bar_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:44.416487+00:00
-- url     : https://prove2.me/theorems/38b0f2fe-dae6-537f-b351-f0c88cfddc13
-- title:
--   Global Theory: ring Of Integers equiv bar comm
-- statement:
--   The Global Theory construction uses the ring Of Integers equiv bar comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingOfIntegersAutCommHostConjugation.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingOfIntegersAutCommHostConjugation.lean#L6-L21

import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_f6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersAutCommHostConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory

theorem GlobalTheory.ringOfIntegers_equiv_bar_comm : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (τ : 𝓞 E ≃+* 𝓞 E) (a : 𝓞 E), τ (H.bar a) = H.bar (τ a) := by sorry
