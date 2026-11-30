-- Prove2me | Theorems.hex_18.hex_1b.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_card_snd
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.card_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:01.325932+00:00
-- url     : https://prove2.me/theorems/181b68c2-81f5-55d4-b08c-cbdaf02a1b65
-- title:
--   Cone Second Weights: card snd
-- statement:
--   The Cone Second Weights construction uses the card snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L128-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L128-L139

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.card_snd (B : Finset (Fin n × Fin n)) (a : Fin n) :
    (B.filter fun p => p.2 = a).card = (univ.filter fun b => (b, a) ∈ B).card := by sorry
