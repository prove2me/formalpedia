-- Prove2me | Theorems.hex_3f.hex_79.Thm_GlobalTheory_CompanionTheory_EllProp_twConj_twConj
-- name    : GlobalTheory.CompanionTheory.EllProp.twConj_twConj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:37:51.667541+00:00
-- url     : https://prove2.me/theorems/3f7972d6-0d8b-549c-bbd9-775a0a126b86
-- title:
--   Ell Prop: tw Conj tw Conj
-- statement:
--   The Ell Prop construction uses the tw Conj tw Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitPreimageEq.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitPreimageEq.lean#L10-L13

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_a4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitPreimageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllProp

theorem GlobalTheory.CompanionTheory.EllProp.twConj_twConj {G : Type*} [Group G] (θ : Monoid.End G) (x g d : G) :
    twConj θ x (twConj θ g d) = twConj θ (g * x) d := by sorry
