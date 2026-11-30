-- Prove2me | Theorems.hex_41.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_new_cross_9e0908c7bfe0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_new_cross_9e0908c7bfe0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:09.690193+00:00
-- url     : https://prove2.me/theorems/41a408bc-e636-599a-8b0c-69b2727c25e3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm new cross 9e0908c7bfe0: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm new cross 9e0908c7bfe0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm new cross 9e0908c7bfe0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm new cross 9e0908c7bfe0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L221-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L221-L238

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_new_cross_9e0908c7bfe0 {y : (Σ k, ι k) → Ω} {N : ℕ} {v : Fin N → Ω} {e : K → ℕ} {G : Fin N → MRing ι}
    (hG : ∀ j, IsMultiHomog (G j) e) (hprop : ∀ i j, v i * aeval y (G j) = v j * aeval y (G i))
    {z : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) (i j : Fin N) :
    z ⟨none, i⟩ * aeval (basePart₂ z) (G j) = z ⟨none, j⟩ * aeval (basePart₂ z) (G i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockPointNorm».«new_cross» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_new_cross_9e0908c7bfe0
