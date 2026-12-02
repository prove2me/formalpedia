-- Prove2me | Theorems.hex_46.hex_0d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_fin
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:53:52.339267+00:00
-- url     : https://prove2.me/theorems/460d1ef3-97fa-4a2e-a204-18a170491c72
-- title:
--   Normal Form Relations: nfs fin
-- statement:
--   The Normal Form Relations construction uses the nfs fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L296-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L296-L318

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
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_fin {Q x : MA.A P (MA.DQ P)} {n : ℕ} (hx : x ∈ NFs L (BB P L) Q n) :
    ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (u : Fin m → List (MA.A P (MA.DQ P))),
      (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧ (∀ j, (u j).length = n ∧ ∀ a ∈ u j, a ∈ MA.hatSet P L) ∧
      x = ∑ j, b j * Q * (u j).prod := by sorry
