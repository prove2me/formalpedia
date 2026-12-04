-- Prove2me | Theorems.hex_13.hex_93.Thm_GlobalTheory_ParPairArrows_card_parPi
-- name    : GlobalTheory.ParPairArrows.card_parPi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:25.506285+00:00
-- url     : https://prove2.me/theorems/1393fc81-9030-549c-ac2c-4d80fb942e56
-- title:
--   Par Pair Arrows: card par Pi
-- statement:
--   The Par Pair Arrows construction uses the card par Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L233-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L233-L241

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.ParPairArrows
open GlobalTheory.SignedHC Finset
variable (G : GridData)

theorem GlobalTheory.ParPairArrows.card_parPi (i : ℕ) : (G.parPi i).card ≤ (G.m + 1) + (G.k - 1) + i * (G.s - 1) := by sorry
