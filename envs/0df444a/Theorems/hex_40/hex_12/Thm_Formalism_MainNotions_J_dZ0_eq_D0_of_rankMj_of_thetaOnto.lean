-- Prove2me | Theorems.hex_40.hex_12.Thm_Formalism_MainNotions_J_dZ0_eq_D0_of_rankMj_of_thetaOnto
-- name    : Formalism.MainNotions.J.dZ0_eq_D0_of_rankMj_of_thetaOnto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:48:21.639197+00:00
-- url     : https://prove2.me/theorems/401259cb-2889-5c98-9c64-0ea3427be76b
-- title:
--   J: d Z0 eq D0 of rank Mj of theta Onto
-- statement:
--   The J construction uses the d Z0 eq D0 of rank Mj of theta Onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L26-L30

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.dZ0_eq_D0_of_rankMj_of_thetaOnto {D : D7} (L : SizeData₂ D) (hM : RankMj D) (h : ThetaOnto D D.what₂.mu0) :
    ∀ j ∈ SizeData₂.lifts D, L.dZ0 j = D.what₂.D0 := by sorry
