-- Prove2me | Theorems.hex_32.hex_aa.Thm_GlobalTheory_PlaceOverPair_exists_over
-- name    : GlobalTheory.PlaceOverPair.exists_over
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:21:07.051139+00:00
-- url     : https://prove2.me/theorems/32aac987-2100-5ef3-8d41-f004cc348c04
-- title:
--   Place Over Pair: exists over
-- statement:
--   The Place Over Pair construction uses the exists over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L19-L23

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
open GlobalTheory GlobalTheory.PlaceOverPair

theorem GlobalTheory.PlaceOverPair.exists_over {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra K E]
    (v : HeightOneSpectrum (𝓞 K)) : ∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 K) = v := by sorry
