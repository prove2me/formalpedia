-- Prove2me | Theorems.hex_04.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isMultiHomog_rename_3f6c701f48f3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isMultiHomog_rename_3f6c701f48f3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:51.94558+00:00
-- url     : https://prove2.me/theorems/0448948f-db79-51a2-a4dc-db898f2d274a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Multi Homog rename 3f6c701f48f3: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Multi Homog rename 3f6c701f48f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Multi Homog rename 3f6c701f48f3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model is Multi Homog rename 3f6c701f48f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L99-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L99-L119

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isMultiHomog_rename_3f6c701f48f3 {κ κ' : Type} [Fintype κ] [Fintype κ']
    (φ : (Σ _ : Unit, κ) → (Σ _ : Unit, κ')) {g : MRing (fun _ : Unit => κ)} {d : Unit → ℕ}
    (hg : IsMultiHomog g d) : IsMultiHomog (rename φ g) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«isMultiHomog_rename» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isMultiHomog_rename_3f6c701f48f3
