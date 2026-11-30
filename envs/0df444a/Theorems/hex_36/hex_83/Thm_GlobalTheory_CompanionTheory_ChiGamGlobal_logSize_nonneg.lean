-- Prove2me | Theorems.hex_36.hex_83.Thm_GlobalTheory_CompanionTheory_ChiGamGlobal_logSize_nonneg
-- name    : GlobalTheory.CompanionTheory.ChiGamGlobal.logSize_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:18.471517+00:00
-- url     : https://prove2.me/theorems/3683a8f4-bc70-5210-8938-7a3ea1a40fe7
-- title:
--   Chi Gam Global: log Size nonneg
-- statement:
--   The Chi Gam Global construction uses the log Size nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjCentMul.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjCentMul.lean#L19-L24

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_1e.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjCentMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChiGamGlobal

theorem GlobalTheory.CompanionTheory.ChiGamGlobal.logSize_nonneg {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} (g : GA E n) :
    0 ≤ logSize g := by sorry
