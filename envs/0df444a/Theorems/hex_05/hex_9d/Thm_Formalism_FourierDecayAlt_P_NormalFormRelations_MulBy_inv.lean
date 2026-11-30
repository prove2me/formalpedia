-- Prove2me | Theorems.hex_05.hex_9d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_inv
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.MulBy.inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:53:35.095981+00:00
-- url     : https://prove2.me/theorems/059d8c3e-63b5-42d5-8584-2a7c249f1a5a
-- title:
--   Mul By: inv
-- statement:
--   The Mul By construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L339-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L339-L343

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.MulBy.inv {a b : MA.A P (MA.DQ P)} {φ} (ha : MulBy a φ) (h : a * b = 1) (h0 : ∀ q, φ q ≠ 0) :
    MulBy b fun q => (φ q)⁻¹ := by sorry
