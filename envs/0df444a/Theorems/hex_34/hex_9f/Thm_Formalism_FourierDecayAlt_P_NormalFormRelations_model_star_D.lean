-- Prove2me | Theorems.hex_34.hex_9f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_D
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.model_star_D
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:37:50.718053+00:00
-- url     : https://prove2.me/theorems/349f9a91-8919-56f5-b9bf-ef119ce52f58
-- title:
--   Normal Form Relations: model star D
-- statement:
--   The Normal Form Relations construction uses the model star D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L155-L160

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.model_star_D (hM : MA.IsModelLevel P (MA.DQ P) L) : star L.Dr = L.Drb ∧ star L.Dri = L.Drbi := by sorry
