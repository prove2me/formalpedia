-- Prove2me | Theorems.hex_25.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_blockFnField_eq_top_6837b8680a0f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_blockFnField_eq_top_6837b8680a0f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:04:56.301182+00:00
-- url     : https://prove2.me/theorems/25308d57-2581-559f-aa86-de787b1cc36c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic block Fn Field eq top 6837b8680a0f: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic block Fn Field eq top 68
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic block Fn Field eq top 6837b8680a0f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic block Fn Field eq top 6837b8680a0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFormsGeneric.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFormsGeneric.lean#L41-L52

import Mathlib
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_06.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullRatiosAlgebraic
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFormsGeneric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_blockFnField_eq_top_6837b8680a0f {y : (Σ k, ι k) → Ω} (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (hB : Birational y) : blockFnField y = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFormsGeneric».«blockFnField_eq_top» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_blockFnField_eq_top_6837b8680a0f
