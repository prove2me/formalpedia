-- Prove2me | Theorems.hex_09.hex_0f.Thm_Formalism_FourierDecayAlt_P_WordCorrespondence_x_rel
-- name    : Formalism.FourierDecayAlt.P.WordCorrespondence.x_rel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:20:58.923768+00:00
-- url     : https://prove2.me/theorems/090fd259-863b-5192-9f06-a70e44a11e39
-- title:
--   Word Correspondence: x rel
-- statement:
--   The Word Correspondence construction uses the x rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ArelStar.lean#L142-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ArelStar.lean#L142-L147

import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_90.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ArelStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordCorrespondence
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBH
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
variable {r₀ r₁ : ℕ} {L₀ : LevelData (Pr V) r₀} {L : LevelData (Pr V') r₁}
variable {st₀ : Start (Pr V)} {st : Start (Pr V')}

theorem Formalism.FourierDecayAlt.P.WordCorrespondence.x_rel (G : Gen T L₀ L) (hQ : ∀ Y, MRel T (st₀.QQ Y) (st.QQ Y)) (hs₀ : IsLevelStart L₀ st₀)
    (hs : IsLevelStart L st) (Y : ℂ) : Rel T (st₀.x Y) (st.x Y) := by sorry
