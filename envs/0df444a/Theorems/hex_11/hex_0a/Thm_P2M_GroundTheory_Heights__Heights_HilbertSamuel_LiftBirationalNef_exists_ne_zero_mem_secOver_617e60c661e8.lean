-- Prove2me | Theorems.hex_11.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_ne_zero_mem_secOver_617e60c661e8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_ne_zero_mem_secOver_617e60c661e8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:58.126137+00:00
-- url     : https://prove2.me/theorems/110a8f4f-44e5-52a0-b4f4-03155802f70a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists ne zero mem sec Over 617e60c661e8: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists ne zero m
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists ne zero mem sec Over 617e60c661e8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists ne zero mem sec Over 617e60c661e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L106-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L106-L120

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_ne_zero_mem_secOver_617e60c661e8 [LinearOrder K] [∀ k, LinearOrder (ι k)] (hB : KH.GlobalSectionsComparisonStatement)
    (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (n : K → ℤ)
    (hg : KH.GeneratedV ℚ (KH.mIdealOver ℚ y) n) : ∃ s ∈ KH.secOver ℚ y n, s ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«exists_ne_zero_mem_secOver» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_ne_zero_mem_secOver_617e60c661e8
