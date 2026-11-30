-- Prove2me | Theorems.hex_3f.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mul_prod_mem_chartLat_75b049e1bc96
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mul_prod_mem_chartLat_75b049e1bc96
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:23:12.667575+00:00
-- url     : https://prove2.me/theorems/3f6b9d31-c8e6-50a6-a8a9-a88d0907afe1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef mul prod mem chart Lat 75b049e1bc96: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef mul prod mem chart La
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef mul prod mem chart Lat 75b049e1bc96 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef mul prod mem chart Lat 75b049e1bc96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L177-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L177-L198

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mul_prod_mem_chartLat_75b049e1bc96 {y : (Σ k, ι k) → Ω} {n : K → ℤ} {s : Ω}
    (hs : s ∈ chartLat y ((fun _ => (-1 : ℤ)) + n) 1) (c' : ∀ k, ι k) :
    s * ∏ k, y ⟨k, c' k⟩ ∈ chartLat y n 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«mul_prod_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mul_prod_mem_chartLat_75b049e1bc96
