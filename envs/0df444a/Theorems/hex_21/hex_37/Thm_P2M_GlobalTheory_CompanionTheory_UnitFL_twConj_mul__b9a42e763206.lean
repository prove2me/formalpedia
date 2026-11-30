-- Prove2me | Theorems.hex_21.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_twConj_mul__b9a42e763206
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_twConj_mul__b9a42e763206
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:20.898888+00:00
-- url     : https://prove2.me/theorems/21372174-3f08-4bcf-b487-d2115933e7e4
-- title:
--   P2 M Global Theory Companion Theory Unit FL tw Conj mul  b9a42e763206: P2 M Global Theory Companion Theory Unit FL tw Conj mul  b9a42e763206
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL tw Conj mul  b9a42e763206 construction uses the P2 M Global Theory Companion Theory Unit FL tw Conj mul  b9a42e763206 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L87-L90

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_twConj_mul__b9a42e763206 {G : Type*} [Group G] (θ : Monoid.End G) (a b d : G) :
    twConj θ (a * b) d = twConj θ b (twConj θ a d) := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«twConj_mul'» := P2M_GlobalTheory_CompanionTheory_UnitFL_twConj_mul__b9a42e763206
