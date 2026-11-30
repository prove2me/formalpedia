-- Prove2me | Theorems.hex_1c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_fibreSum_pencil_4d4e1a40f275
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_fibreSum_pencil_4d4e1a40f275
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:21.501533+00:00
-- url     : https://prove2.me/theorems/1cd4f75d-588c-4580-a0f3-6f8dc20ca556
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil fibre Sum pencil 4d4e1a40f275: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil fibre Sum pencil 4d4e1a40f275
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil fibre Sum pencil 4d4e1a40f275 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil fibre Sum pencil 4d4e1a40f275 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L130-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L130-L140

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_fibreSum_pencil_4d4e1a40f275 {e : ℕ} {Q : Ideal (MRing ι)} (hQ : IsArithVar Q (e + 1))
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} (hΨ : IsGoodProj Q Ψ)
    {α β : ((Σ k, ι k) → ℂ) → ℝ} (hα : IsC2AlongSheets Q Ψ α) (hβ : IsC2AlongSheets Q Ψ β) (a b : ℝ)
    {φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ} (hφ : ∀ j, ∀ z ∈ mcPts Q, φ j z = a * α z + b * β z)
    (g : ((Σ k, ι k) → ℂ) → ℝ) (y : Fin e → ℂ) :
    ∑ᶠ w ∈ fibre Q Ψ y, sheetDensity Q Ψ φ g y w = ∑ i ∈ Finset.range (e + 1),
      (e.choose i : ℝ) * b ^ i * a ^ (e - i) * ∑ᶠ w ∈ fibre Q Ψ y, sheetDensity Q Ψ (mixW α β i) g y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«fibreSum_pencil» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_fibreSum_pencil_4d4e1a40f275
