-- Prove2me | Theorems.hex_17.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_sameOrbit_of_blockProportional_f3d322ab4990
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_sameOrbit_of_blockProportional_f3d322ab4990
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:20.288227+00:00
-- url     : https://prove2.me/theorems/178deaf0-fa4d-53b6-ae06-800bf162c644
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form same Orbit of block Proportional f3d322ab4990: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form same Orbit of blo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form same Orbit of block Proportional f3d322ab4990 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form same Orbit of block Proportional f3d322ab4990 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L45-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L45-L60

import Mathlib
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_88.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResNullForm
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology Set
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResNullForm
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_sameOrbit_of_blockProportional_f3d322ab4990 {a b : (Σ k, ι k) → ℂ} (ha : ∀ k, ∃ i, a ⟨k, i⟩ ≠ 0)
    (hb : ∀ k, ∃ i, b ⟨k, i⟩ ≠ 0) (h : ∀ k (i i' : ι k), a ⟨k, i⟩ * b ⟨k, i'⟩ = a ⟨k, i'⟩ * b ⟨k, i⟩) :
    SameOrbit a b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResNullForm».«sameOrbit_of_blockProportional» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_sameOrbit_of_blockProportional_f3d322ab4990
