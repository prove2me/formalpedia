-- Prove2me | Theorems.hex_3b.hex_c2.Thm_GlobalTheory_T_embeddingSign_alternate_of_sign_neg
-- name    : GlobalTheory.T.embeddingSign_alternate_of_sign_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:48:35.104377+00:00
-- url     : https://prove2.me/theorems/3bc264d2-78a8-5371-a0a6-9b0523d7e251
-- title:
--   T: embedding Sign alternate of sign neg
-- statement:
--   The T construction uses the embedding Sign alternate of sign neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EmbeddingSignAlternateOfSignNegStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EmbeddingSignAlternateOfSignNegStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bf.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingSignAlternateOfSignNeg
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_71.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingSignAlternateOfSignNegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.embeddingSign_alternate_of_sign_neg : ∀ {fr : Formalism.HC.Frame} (ε : ℤˣ) (τ φ : fr.GG), φ.1.2 = -1 → Alternates (fun i : ZMod (orderOf φ) => pos ε (letter τ φ i)) ∧ Alternates (fun i : ZMod (orderOf φ) => !pos ε (letter τ φ i)) := by sorry
