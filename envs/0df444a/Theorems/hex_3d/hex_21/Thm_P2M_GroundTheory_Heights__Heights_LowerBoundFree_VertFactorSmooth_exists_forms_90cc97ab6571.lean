-- Prove2me | Theorems.hex_3d.hex_21.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:59.009297+00:00
-- url     : https://prove2.me/theorems/3d21474b-f35f-5a6f-9c40-09694409169d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth exists forms 90cc97ab6571: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth exists forms 90cc97ab6571
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth exists forms 90cc97ab6571 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth exists forms 90cc97ab6571 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L171-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L171-L232

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571 (D : ComponentData II Ψ K ι Ω E) {p : ℕ} (hp : p ∈ D.S)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    ∃ (dG dH : K → ℕ) (G H : MRing ι), IsMultiHomog G dG ∧ IsMultiHomog H dH ∧
      (fun k => (dG k : ℤ) - dH k) = D.vdeg p ∧
      aeval D.y G * aeval D.y (D.vden p) = aeval D.y (D.vnum p) * aeval D.y H ∧
      eval z (map (Int.castRingHom ℂ) H) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«exists_forms» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571
