-- Prove2me | Theorems.hex_1c.hex_ce.Thm_GlobalTheory_CompanionTheory_QuotUnfold_reidx_apply
-- name    : GlobalTheory.CompanionTheory.QuotUnfold.reidx_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:47:11.924582+00:00
-- url     : https://prove2.me/theorems/1cceb9e0-3a22-423d-b886-ef8c363a42b5
-- title:
--   Quot Unfold: reidx apply
-- statement:
--   The Quot Unfold construction uses the reidx apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L136-L137

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold

theorem GlobalTheory.CompanionTheory.QuotUnfold.reidx_apply {K : Type*} [Group K] (S : Subgroup K) (q : K ⧸ S) (s : S) :
    reidx S (q, s) = (s : K) * q.out⁻¹ := by sorry
