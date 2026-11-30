-- Prove2me | Theorems.hex_2b.hex_17.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_sgnB_anti
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.sgnB_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:00.298396+00:00
-- url     : https://prove2.me/theorems/2b17d28a-906d-5ee3-ad28-c7ba03074c1b
-- title:
--   Cone Second Weights: sgn B anti
-- statement:
--   The Cone Second Weights construction uses the sgn B anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L101-L104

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.sgnB_anti (B : Finset (Fin n × Fin n)) (a b : Fin n) : sgnB B b a = - sgnB B a b := by sorry
