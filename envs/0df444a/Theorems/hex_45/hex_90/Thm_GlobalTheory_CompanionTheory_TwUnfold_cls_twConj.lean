-- Prove2me | Theorems.hex_45.hex_90.Thm_GlobalTheory_CompanionTheory_TwUnfold_cls_twConj
-- name    : GlobalTheory.CompanionTheory.TwUnfold.cls_twConj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:26:55.784602+00:00
-- url     : https://prove2.me/theorems/45902689-3a4a-5a9f-8a1f-9f1493336d47
-- title:
--   Tw Unfold: cls tw Conj
-- statement:
--   The Tw Unfold construction uses the cls tw Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L104-L111

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R C : Type*} [Group G] [Group R]
  {ι : R →* G} {θ : Monoid.End G} {θR : Monoid.End R} {cls : R → C} {rep : C → R}

theorem GlobalTheory.CompanionTheory.TwUnfold.cls_twConj (hcls : ∀ c d, cls d = c ↔ TwConjugate θR (rep c) d) (r d : R) :
    cls (twConj θR r d) = cls d := by sorry
