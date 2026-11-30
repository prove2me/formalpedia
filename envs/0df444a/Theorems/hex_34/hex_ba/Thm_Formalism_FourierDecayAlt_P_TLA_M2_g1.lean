-- Prove2me | Theorems.hex_34.hex_ba.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g1
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.g1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:22:17.464759+00:00
-- url     : https://prove2.me/theorems/34ba33b2-f1ad-59e6-9c44-2e15e67aa385
-- title:
--   M2: g1
-- statement:
--   The M2 construction uses the g1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L313-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L313-L316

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

theorem Formalism.FourierDecayAlt.P.TLA.M2.g1 {st : Start A} {X φ τ α β γ : SlopeTestRemainingChoices S A} (hα : kMat st α) (hβ : kMat st β) (hγ : kMat st γ) :
    α * (X * β - β * X) * γ ∈ dSpan st X φ τ := by sorry
