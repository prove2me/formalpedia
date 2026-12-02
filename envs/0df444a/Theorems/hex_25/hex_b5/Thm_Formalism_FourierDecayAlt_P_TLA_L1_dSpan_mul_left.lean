-- Prove2me | Theorems.hex_25.hex_b5.Thm_Formalism_FourierDecayAlt_P_TLA_L1_dSpan_mul_left
-- name    : Formalism.FourierDecayAlt.P.TLA.L1.dSpan_mul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:01:01.264366+00:00
-- url     : https://prove2.me/theorems/25b5f4b2-736f-52c7-bc59-9790423aca47
-- title:
--   L1: d Span mul left
-- statement:
--   The L1 construction uses the d Span mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L139-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L139-L150

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.L1.dSpan_mul_left {st : Start A} {X φ τ M α' : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) (hα : kMat st α')
    (hφ : Commute α' φ) (hτ : Commute α' τ) : α' * M ∈ dSpan st X φ τ := by sorry
