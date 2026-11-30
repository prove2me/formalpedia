-- Prove2me | Theorems.hex_1f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_relSecM_le_map_91d99ff34fb5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_relSecM_le_map_91d99ff34fb5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:11.575188+00:00
-- url     : https://prove2.me/theorems/1f47e3fb-8bfe-50c3-9946-dee32c1b1648
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound rel Sec M le map 91d99ff34fb5: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound rel Sec M le map 91d99ff34fb5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound rel Sec M le map 91d99ff34fb5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound rel Sec M le map 91d99ff34fb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L38-L47

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_relSecM_le_map_91d99ff34fb5 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (b : K → ℕ) :
    relSecM R y b ≤ (weightedHomogeneousSubmodule R (blockWeight (ι := ι)) b).map (aeval y).toLinearMap := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«relSecM_le_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_relSecM_le_map_91d99ff34fb5
