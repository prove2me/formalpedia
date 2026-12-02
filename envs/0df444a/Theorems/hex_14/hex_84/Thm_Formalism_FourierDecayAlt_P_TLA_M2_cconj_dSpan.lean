-- Prove2me | Theorems.hex_14.hex_84.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cconj_dSpan
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.cconj_dSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:35.29041+00:00
-- url     : https://prove2.me/theorems/1484cc4a-e8bb-544b-9657-9daf05b56d49
-- title:
--   M2: cconj d Span
-- statement:
--   The M2 construction uses the cconj d Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L437-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L437-L464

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

theorem Formalism.FourierDecayAlt.P.TLA.M2.cconj_dSpan {st : Start A} {X φ τ c ci : SlopeTestRemainingChoices S A} (hc : kMat st c) (hci : kMat st ci)
    (hφ : Commute ci φ) (hτ : Commute ci τ) {M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) :
    ci * M * c ∈ dSpan st X φ τ := by sorry
