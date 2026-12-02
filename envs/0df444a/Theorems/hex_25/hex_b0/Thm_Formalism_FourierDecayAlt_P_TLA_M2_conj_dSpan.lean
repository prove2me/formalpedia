-- Prove2me | Theorems.hex_25.hex_b0.Thm_Formalism_FourierDecayAlt_P_TLA_M2_conj_dSpan
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.conj_dSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:06:16.73372+00:00
-- url     : https://prove2.me/theorems/25b0a999-28a3-454c-bda9-d4dff1a0d692
-- title:
--   M2: conj d Span
-- statement:
--   The M2 construction uses the conj d Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L386-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L386-L435

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.TLA.M2.conj_dSpan {st : Start A} {X φ τ W Wi s : SlopeTestRemainingChoices S A} (hWW : Wi * W = 1)
    (hk : ∀ M, kMat st M → Commute W M ∧ Commute Wi M ∧ Commute s M)
    (hφ : Commute Wi φ) (hτ : Commute Wi τ)
    (hX : Wi * X * W = X - s) {M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) : Wi * M * W ∈ dSpan st X φ τ := by sorry
