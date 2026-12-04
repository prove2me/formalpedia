-- Prove2me | Theorems.hex_30.hex_2f.Thm_GlobalTheory_SplitIdem_singleAt_ne
-- name    : GlobalTheory.SplitIdem.singleAt_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:39.223144+00:00
-- url     : https://prove2.me/theorems/302f3825-5c37-59ae-9679-f6bc0242e0a8
-- title:
--   Split Idem: single At ne
-- statement:
--   The Split Idem construction uses the single At ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles.lean#L33-L37

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitIdem
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.SplitIdem.singleAt_ne {v w : HeightOneSpectrum (𝓞 L⁺)} (t : v.adicCompletion L⁺) (h : w ≠ v) :
    singleAt (L := L) v t w = 0 := by sorry
