-- Prove2me | Theorems.hex_1e.hex_88.Thm_GlobalTheory_CompanionTheory_LocFlagPf_logn_flag
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.logn_flag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:04.46884+00:00
-- url     : https://prove2.me/theorems/1e88c885-bfc9-5207-b79c-337e5e442132
-- title:
--   Loc Flag Pf: logn flag
-- statement:
--   The Loc Flag Pf construction uses the logn flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L231-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L231-L266

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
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
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.logn_flag (v : InfinitePlace E) (W W₂ W' : Submodule E (Fin n → E)) (x : GlobalTheory.CuspRep.GA E n)
    (y : GL (Fin n) ℂ) (hX : y.val - 1 ∈ nilrad (locSub v W) (locSub v W₂))
    (hW' : W' ≤ W ∨ (W ≤ W' ∧ W' ≤ W₂)) :
    lognInf v (frame (embInf n v y * x) (basisMat W')) = lognInf v (frame x (basisMat W')) := by sorry
