-- Prove2me | Theorems.hex_37.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_fibreSum_sub_le_bc417eb0f03f
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_fibreSum_sub_le_bc417eb0f03f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:15.136017+00:00
-- url     : https://prove2.me/theorems/37fa34da-cb45-5e44-a81a-5fbc9c3b3573
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set abs fibre Sum sub le bc417eb0f03f: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set abs fib
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set abs fibre Sum sub le bc417eb0f03f construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set abs fibre Sum sub le bc417eb0f03f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/SegreEqSmulOfEqvGen.lean#L78-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/SegreEqSmulOfEqvGen.lean#L78-L102

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_4b.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveComplexPoint
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_57.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_SegreEqSmulOfEqvGen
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {e : ℕ}
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_fibreSum_sub_le_bc417eb0f03f (P : Ideal (MRing ι))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (0 + 1) → ℂ)) (φ : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ)
    (g g' : ((Σ k, ι k) → ℂ) → ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hP : 0 < degC P)
    (hg : ∀ z ∈ mcPts P, |g z - g' z| ≤ c) (y : Fin 0 → ℂ) :
    |(∑ᶠ w ∈ fibre P Ψ y, sheetDensity P Ψ φ g y w) - ∑ᶠ w ∈ fibre P Ψ y, sheetDensity P Ψ φ g' y w|
      ≤ c * degC P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«HeightsSet».«abs_fibreSum_sub_le» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_fibreSum_sub_le_bc417eb0f03f
