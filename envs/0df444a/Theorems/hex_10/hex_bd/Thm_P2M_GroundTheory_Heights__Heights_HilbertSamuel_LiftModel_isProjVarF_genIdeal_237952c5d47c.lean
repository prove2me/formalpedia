-- Prove2me | Theorems.hex_10.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isProjVarF_genIdeal_237952c5d47c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isProjVarF_genIdeal_237952c5d47c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:32.860274+00:00
-- url     : https://prove2.me/theorems/10bd8612-fd3b-55ca-8ea3-57de5da1c645
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Proj Var F gen Ideal 237952c5d47c: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Proj Var F gen Ideal 237952c5d47c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Proj Var F gen Ideal 237952c5d47c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Proj Var F gen Ideal 237952c5d47c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L137-L142

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isProjVarF_genIdeal_237952c5d47c {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type}
    [Field Ω] {y : (Σ k, ι k) → Ω} {D : ℕ} (hV : IsArithVar (mCoordIdeal y) (D + 1)) :
    IsProjVarF (KH.genIdeal y) D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«isProjVarF_genIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isProjVarF_genIdeal_237952c5d47c
