-- Prove2me | Theorems.hex_0b.hex_5a.Thm_GlobalTheory_LKDef_MoveDef_of_isTest
-- name    : GlobalTheory.LKDef.MoveDef.of_isTest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:05:17.846147+00:00
-- url     : https://prove2.me/theorems/0b5a936b-7cb8-52ca-afc8-fa1d27842f86
-- title:
--   Move Def: of is Test
-- statement:
--   The Move Def construction uses the of is Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L217-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L217-L222

import Mathlib
import Definitions.hex_52.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKDef.MoveDef.of_isTest (H : MoveDef) (G : HTGroup p) (ha : G.a = 1) (hn : Odd G.n) (wt sel : Polynomial G.F → ℂ)
    (hsel : IsSel G sel) (L : G.Level) (f : G.GAf → ℂ)
    (hf : IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f) (r : ℕ) (hr : 0 < r) (K : Subgroup (Gr G r))
    (φ : Gr G r → ℂ) (hφ : IsTest (sigG G r) (KHT p G.m G.n r G.Fw) K φ) :
    markedSumIrr G wt sel L.K.toSubgroup f r K φ = dSumIrr G wt L.K.toSubgroup f r K φ := by sorry
