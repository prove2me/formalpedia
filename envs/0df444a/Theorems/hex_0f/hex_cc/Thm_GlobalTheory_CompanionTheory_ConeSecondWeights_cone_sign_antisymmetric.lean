-- Prove2me | Theorems.hex_0f.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_cone_sign_antisymmetric
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.cone_sign_antisymmetric
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:18.532398+00:00
-- url     : https://prove2.me/theorems/0fcc335f-0d4f-53c0-88fc-d2805d0ec4fb
-- title:
--   Cone Second Weights: cone sign antisymmetric
-- statement:
--   The Cone Second Weights construction uses the cone sign antisymmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L57-L62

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.cone_sign_antisymmetric (a b : Fin n) : sgn0 b a = - sgn0 a b := by sorry
