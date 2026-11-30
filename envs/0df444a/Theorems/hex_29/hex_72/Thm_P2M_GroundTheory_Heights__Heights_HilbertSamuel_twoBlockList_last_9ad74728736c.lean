-- Prove2me | Theorems.hex_29.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_last_9ad74728736c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_last_9ad74728736c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:30:49.172511+00:00
-- url     : https://prove2.me/theorems/29724a4b-9a51-41de-9874-d446d650af81
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List last 9ad74728736c: P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List last 9ad74728736c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List last 9ad74728736c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List last 9ad74728736c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModel.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModel.lean#L48-L51

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_cd.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DoubleBlock
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_last_9ad74728736c (m m' : ConeMetric ℂ (Ix κ)) (D : ℕ) :
    twoBlockList m m' D (D + 1) = fun _ => blockLine m 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«twoBlockList_last» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_last_9ad74728736c
