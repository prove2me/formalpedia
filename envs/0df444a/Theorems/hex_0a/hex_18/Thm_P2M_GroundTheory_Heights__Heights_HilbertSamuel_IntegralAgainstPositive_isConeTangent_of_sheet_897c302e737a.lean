-- Prove2me | Theorems.hex_0a.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isConeTangent_of_sheet_897c302e737a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isConeTangent_of_sheet_897c302e737a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:47.268037+00:00
-- url     : https://prove2.me/theorems/0a18eebf-4927-5002-98d1-323f4e022d01
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Cone Tangent of sheet 897c302e737a: P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Cone
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Cone Tangent of sheet 897c302e737a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Cone Tangent of sheet 897c302e737a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L34-L48

import Mathlib
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralAgainstPositive
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isConeTangent_of_sheet_897c302e737a {P0 P : Ideal (MRing ι)} (hP0 : P0 ≤ P) {e : ℕ}
    {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {y : Fin e → ℂ} (hγ : AnalyticAt ℂ γ y)
    (hpts : ∀ᶠ y' in 𝓝 y, γ y' ∈ mcPts P) (ξ : Fin e → ℂ) :
    IsConeTangent (Int.castRingHom ℂ) P0 (γ y) (fderiv ℂ γ y ξ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntegralAgainstPositive».«isConeTangent_of_sheet» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isConeTangent_of_sheet_897c302e737a
