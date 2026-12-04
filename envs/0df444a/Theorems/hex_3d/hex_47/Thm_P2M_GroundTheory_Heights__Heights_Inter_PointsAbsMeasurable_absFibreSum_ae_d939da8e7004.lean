-- Prove2me | Theorems.hex_3d.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_absFibreSum_ae_d939da8e7004
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_absFibreSum_ae_d939da8e7004
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:47:50.726492+00:00
-- url     : https://prove2.me/theorems/3d4739ca-2dcb-53fc-acad-1ee875b72e8f
-- title:
--   P2 M Ground Theory Heights  Heights Inter Points Abs Measurable abs Fibre Sum ae d939da8e7004: P2 M Ground Theory Heights  Heights Inter Points Abs Measurable abs Fibre Sum ae d939da8e7004
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Points Abs Measurable abs Fibre Sum ae d939da8e7004 construction uses the P2 M Ground Theory Heights  Heights Inter Points Abs Measurable abs Fibre Sum ae d939da8e7004 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPtsAbsMeasurable.lean#L93-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPtsAbsMeasurable.lean#L93-L125

import Mathlib
import Definitions.hex_21.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAbsMeasurable
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Definitions.hex_4a.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory Set Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Inter.PointsAbsMeasurable
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_absFibreSum_ae_d939da8e7004 (R : AnLogRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι)
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (hL : ∀ j, IsSmoothHerm (L j))
    (hA : IsSmoothHerm A) (hs : IsSectionOn P A s) :
    ∀ᵐ y, ∑ᶠ w ∈ fibre P Ψ y, |sheetDensity P Ψ (pot L) (logNorm A s) y w| =
      ∑ᶠ x ∈ brQ R Ψ ⁻¹' {y} \ brBad R Ψ,
        |logNorm A s (R.lift x x) * pushDens R.A (fun j => potOf R (L j)) (brQ R Ψ) x| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PointsAbsMeasurable».«absFibreSum_ae» := P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_absFibreSum_ae_d939da8e7004
