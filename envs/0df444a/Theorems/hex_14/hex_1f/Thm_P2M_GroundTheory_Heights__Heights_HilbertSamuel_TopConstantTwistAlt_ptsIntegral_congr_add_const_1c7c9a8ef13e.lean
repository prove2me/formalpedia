-- Prove2me | Theorems.hex_14.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_ptsIntegral_congr_add_const_1c7c9a8ef13e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_ptsIntegral_congr_add_const_1c7c9a8ef13e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:29.51505+00:00
-- url     : https://prove2.me/theorems/141f92f9-2818-588d-a5f6-59dcb1499f45
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt pts Integral congr add const 1c7c9a8ef13e: P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt pts Integ
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt pts Integral congr add const 1c7c9a8ef13e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt pts Integral congr add const 1c7c9a8ef13e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopConstantTwist.lean#L25-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopConstantTwist.lean#L25-L45

import Mathlib
import Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
import Definitions.hex_73.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PTelescope
import Definitions.hex_f5.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheetA
import Definitions.hex_75.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopConstantTwist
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TopConstantTwistAlt
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_ptsIntegral_congr_add_const_1c7c9a8ef13e (P : Ideal (MRing ι)) (φ φ' : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    (C : Fin e → ℝ) (h : ∀ j z, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → φ j z = φ' j z + C j)
    (g : ((Σ k, ι k) → ℂ) → ℝ) : ptsIntegral P φ g = ptsIntegral P φ' g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TopConstantTwistAlt».«ptsIntegral_congr_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_ptsIntegral_congr_add_const_1c7c9a8ef13e
