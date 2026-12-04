-- Prove2me | Theorems.hex_1c.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_116647d1cc72
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_116647d1cc72
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:42.094053+00:00
-- url     : https://prove2.me/theorems/1cc0e2e3-84a9-5efb-9142-1142bbcdb05d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral 116647d1cc72: P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral 116647d1cc72
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral 116647d1cc72 construction uses the P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral 116647d1cc72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L146-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L146-L194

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
open GroundTheory.Heights₂.Heights.FiniteCovolume
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_116647d1cc72 (h : HermitianForm F E W) (v : Basis ι E W)
    (h₁ : ∀ M : Majorant h v,
      UnfoldAlongSubgroup.Statement (archUnitary h v) ((InfinitePlace E → ℂ) × M.stab))
    (h₂ : HaarParabolicCoordinates.Statement h v) (h₃ : StabilizerCovolumeFinite.Statement h v)
    (M : Majorant h v) (c : InfinitePlace E → ℝ) (hc : ∀ w, 0 < c w)
    (μ : Measure (archUnitary h v)) [μ.IsHaarMeasure]
    (D : ℕ) (La : AddSubgroup W) (x₀ : W) (hLa : IsDIntegral h D La) (hx₀ : x₀ ∈ La) (hne : x₀ ≠ 0)
    (hiso : h.toSesq x₀ x₀ = 0) (FD : Set (archUnitary h v))
    (hFD : IsFundamentalDomain (vecStabGroup h v La x₀) FD μ) :
    μ (FD ∩ {g | wlen M c (invApply g (vecAt v x₀)) < 1}) < ⊤ ∧
      ∀ t : ℝ, 0 < t → μ (FD ∩ {g | wlen M c (invApply g (vecAt v x₀)) < t}) =
        ENNReal.ofReal t ^ (2 * finrank ℚ F * (finrank E W - 1)) *
          μ (FD ∩ {g | wlen M c (invApply g (vecAt v x₀)) < 1}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«wUnfoldingIntegral» := P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_116647d1cc72
