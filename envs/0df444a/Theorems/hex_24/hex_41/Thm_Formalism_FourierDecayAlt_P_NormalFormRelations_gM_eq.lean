-- Prove2me | Theorems.hex_24.hex_41.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_gM_eq
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.gM_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:58.646362+00:00
-- url     : https://prove2.me/theorems/244155f6-3a05-5ae8-8fb9-0e33b1d50c4b
-- title:
--   Normal Form Relations: g M eq
-- statement:
--   The Normal Form Relations construction uses the g M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L287-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L287-L294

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.gM_eq (hM : MA.IsModelLevel P (MA.DQ P) L) (l0 : ℕ) {S : Type} [Fintype S] [DecidableEq S]
    (w : List (Letter ℂ S)) (e : Ix S) :
    gM P l0 L w e = ((ofWord L (MA.startM P (MA.DQ P) l0) w).F * TL.bTA L w) e e1 := by sorry
