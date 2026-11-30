-- Prove2me | Theorems.hex_33.hex_ba.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_tw_ins_mk
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.tw_ins_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:41:03.1932+00:00
-- url     : https://prove2.me/theorems/33ba028c-1c96-5963-9d94-b4f0a71df7a9
-- title:
--   Twisted Transfer: tw ins mk
-- statement:
--   The Twisted Transfer construction uses the tw ins mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L99-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L99-L113

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.tw_ins_mk (a : S) (t : ℂ) (x y z w : SlopeTestRemainingChoices S A) (hx : Tw f fi t x) (hw : Tw f fi t w)
    (hy : cj f fi y = y) (hz : cj f fi z = z) : Tw f fi t (ins a !![x, y; z, w]) := by sorry
