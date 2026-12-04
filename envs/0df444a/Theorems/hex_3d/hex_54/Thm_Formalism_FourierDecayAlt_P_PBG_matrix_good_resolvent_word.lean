-- Prove2me | Theorems.hex_3d.hex_54.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_resolvent_word
-- name    : Formalism.FourierDecayAlt.P.PBG.matrix_good_resolvent_word
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:32:31.437359+00:00
-- url     : https://prove2.me/theorems/3d54eb76-987d-5de2-a264-979b12cd84cf
-- title:
--   PBG: matrix good resolvent word
-- statement:
--   The PBG construction uses the matrix good resolvent word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L170-L178

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.PBG.matrix_good_resolvent_word (QQ : ℂ → Wd.M2 (D.Op (B.Mat k ρ → V))) (hQ : ∀ Y p q, OpG (QQ Y p q)) :
    ∀ w : List (Wd.Letter ℂ S), SlopeTestChoicesGrowth (D.RRop QQ w)
  := by sorry
