-- Prove2me | Theorems.hex_25.hex_63.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_hats_Gpow
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.hats_Gpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:50:09.512313+00:00
-- url     : https://prove2.me/theorems/25639de9-d81d-5faf-b359-2decf1defaf3
-- title:
--   Normal Form Relations: hats Gpow
-- statement:
--   The Normal Form Relations construction uses the hats Gpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L76-L83

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.hats_Gpow (s : ℕ) (h : List A) (hh : ∀ a ∈ h, a ∈ hats L) :
    ∃ h' : List A, h'.length = h.length ∧ (∀ a ∈ h', a ∈ hats L) ∧ h.prod * L.G ^ s = L.G ^ s * h'.prod := by sorry
