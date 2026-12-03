-- Prove2me | Theorems.hex_10.hex_df.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_colLift
-- name    : Formalism.FourierDecayAlt.P.TLA.ColumnLift.colLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:23:25.831084+00:00
-- url     : https://prove2.me/theorems/10df8d7a-d655-5f13-8c72-1e12a7fcbad9
-- title:
--   Column Lift: col Lift
-- statement:
--   The Column Lift construction uses the col Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LetterLiftOfParts.lean#L141-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LetterLiftOfParts.lean#L141-L265

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.ColumnLift.colLift {L : LevelData A r} {st : Start A} {n : ℕ} {Lf : ℕ → ℕ → A → Prop} (hst : IsLevelStart L st)
    (hS : LiftSys L st n Lf) (hn : r + 1 ≤ n) {E s V W u f t aa z2 : A} {X M : SlopeTestRemainingChoices S A} (hX : X = io E)
    (hs : ∀ Y, Commute (st.x Y) s) (hV : ∀ Y, Commute (st.x Y) V) (hW : ∀ Y, Commute (st.x Y) W)
    (hf : ∀ Y, Commute (st.x Y) f) (ht : ∀ Y, Commute (st.x Y) t)
    (hu : s * (E * V + W) = u) (hLu : Lf n (3 * (r + 1) * n) u) (ha : s * f * V = aa)
    (hLa : Lf n (8 * (r + 1) * n) aa) (hz : s * f * t * V = z2 * aa) (hLz : Lf 0 r z2)
    (hM : M - X ∈ dSpan st X (io f) (io t)) (e e' : Ix S) :
    Lf n (9 * (r + 1) * n) ((io s * (M * io V + io W) : SlopeTestRemainingChoices S A) e e') := by sorry
