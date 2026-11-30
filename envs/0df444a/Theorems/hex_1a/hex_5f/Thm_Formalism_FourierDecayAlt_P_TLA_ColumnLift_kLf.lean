-- Prove2me | Theorems.hex_1a.hex_5f.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_kLf
-- name    : Formalism.FourierDecayAlt.P.TLA.ColumnLift.kLf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:37.101048+00:00
-- url     : https://prove2.me/theorems/1a5f7223-e5ad-5207-9067-8c28c11ac67e
-- title:
--   Column Lift: k Lf
-- statement:
--   The Column Lift construction uses the k Lf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LetterLiftOfParts.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LetterLiftOfParts.lean#L15-L27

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

theorem Formalism.FourierDecayAlt.P.TLA.ColumnLift.kLf {L : LevelData A r} {st : Start A} {n : ℕ} {Lf : ℕ → ℕ → A → Prop} (hS : LiftSys L st n Lf) {a : A}
    (ha : a ∈ kAlg st) : Lf 0 0 a := by sorry
