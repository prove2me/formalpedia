-- Prove2me | Theorems.hex_2b.hex_5f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_ofWord_rel
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.ofWord_rel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:01.223614+00:00
-- url     : https://prove2.me/theorems/2b5f834c-d624-5c72-b84f-58d1246dc521
-- title:
--   Normal Form Relations: of Word rel
-- statement:
--   The Normal Form Relations construction uses the of Word rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L259-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L259-L277

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.ofWord_rel {R : SRel A A'} (hR : R.InvClosed) {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    (hSL : IsStarLevel L) (hSL' : IsStarLevel L')
    {st : Start A} {st' : Start A'} (hs : IsLevelStart L st) (hs' : IsLevelStart L' st') (hq : st.q = st'.q)
    (hi : st.inv = st'.inv) (hQ : ∀ Y, star Y = Y → (R.mat (Fin 2)).r (st.QQ Y) (st'.QQ Y))
    (w : List (Letter ℂ S)) (hw : AdmRec L st w) :
    AdmRec L' st' w ∧ FrRel R st.inv (ofWord L st w) (ofWord L' st' w) := by sorry
