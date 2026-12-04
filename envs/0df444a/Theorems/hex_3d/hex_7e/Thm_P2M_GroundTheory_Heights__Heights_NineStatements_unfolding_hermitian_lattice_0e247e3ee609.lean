-- Prove2me | Theorems.hex_3d.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_unfolding_hermitian_lattice_0e247e3ee609
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_unfolding_hermitian_lattice_0e247e3ee609
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:42.12976+00:00
-- url     : https://prove2.me/theorems/3d7e93ac-8075-5312-8628-b5e3ee6035cc
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements unfolding hermitian lattice 0e247e3ee609: P2 M Ground Theory Heights  Heights Nine Statements unfolding hermitian lattice 0e247e3ee609
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements unfolding hermitian lattice 0e247e3ee609 construction uses the P2 M Ground Theory Heights  Heights Nine Statements unfolding hermitian lattice 0e247e3ee609 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L279-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L279-L325

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Definitions.hex_b3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfoldingIntegral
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder
universe u
open GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
attribute [local instance] archMulAction
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
variable {W : Type u} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_unfolding_hermitian_lattice_0e247e3ee609 :
    ∀ (M' : IndefiniteRowSideFullHecke.FiniteCovolume.Majorant (divisionPairOfAdelicFormsFaceColumnsData h v)) (c : InfinitePlace E → ℝ), (∀ w, 0 < c w) →
    ∀ (L : Submodule (𝓞 E) (Fin N → E)) (v₀ : Fin N → E),
    IndefiniteRowSideFullHecke.FiniteCovolume.IsLattice L → (∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ ((divisionPairOfAdelicFormsFaceColumnsData h v).h x y)) →
    v₀ ∈ L → v₀ ≠ 0 → (divisionPairOfAdelicFormsFaceColumnsData h v).h v₀ v₀ = 0 →
    ∀ μ : Measure (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)), μ.IsHaarMeasure →
    ∃ s : Set (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)), MeasurableSet s ∧
      IsFundamentalDomain (IndefiniteRowSideFullHecke.FiniteCovolume.gammaVecInf (divisionPairOfAdelicFormsFaceColumnsData h v) L v₀) s μ ∧
      (∫⁻ g in s, wBelowInd M' c v₀ 1 g ∂μ) < ⊤ ∧
      ∀ t : ℝ, 0 < t → (∫⁻ g in s, wBelowInd M' c v₀ t g ∂μ) =
        ENNReal.ofReal t ^ (2 * IndefiniteRowSideFullHecke.FiniteCovolume.fDeg E * (N - 1)) *
          ∫⁻ g in s, wBelowInd M' c v₀ 1 g ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«unfolding_hermitian_lattice» := P2M_GroundTheory_Heights__Heights_NineStatements_unfolding_hermitian_lattice_0e247e3ee609
