-- Prove2me | Theorems.hex_01.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_lintegral_wBelowInd_ca952dddfad0
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_lintegral_wBelowInd_ca952dddfad0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:35.487671+00:00
-- url     : https://prove2.me/theorems/018ca89f-c12f-5782-a849-850833abe980
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements lintegral w Below Ind ca952dddfad0: P2 M Ground Theory Heights  Heights Nine Statements lintegral w Below Ind ca952dddfad0
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements lintegral w Below Ind ca952dddfad0 construction uses the P2 M Ground Theory Heights  Heights Nine Statements lintegral w Below Ind ca952dddfad0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L264-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L264-L277

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Definitions.hex_b3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfoldingIntegral
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_lintegral_wBelowInd_ca952dddfad0 (M : Majorant h v) (c : InfinitePlace E → ℝ) (μ : Measure (archUnitary h v))
    (x₀ : W) (s : Set (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v))) (t : ℝ) :
    ∫⁻ g in s, wBelowInd (majOf M) c (v.equivFun x₀) t g ∂(μ.map (realMeas h v)) =
      μ (realMeas h v ⁻¹' s ∩ {g | wlen M c (invApply g (vecAt v x₀)) < t}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«lintegral_wBelowInd» := P2M_GroundTheory_Heights__Heights_NineStatements_lintegral_wBelowInd_ca952dddfad0
