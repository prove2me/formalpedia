-- Prove2me | Theorems.hex_1a.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_exists_iff_forall_isFundamentalDomain_0bf96b487955
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_exists_iff_forall_isFundamentalDomain_0bf96b487955
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:27:55.990957+00:00
-- url     : https://prove2.me/theorems/1a2fd363-9a58-5252-aced-1a98de61ef81
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding exists iff forall is Fundamental Domain 0bf96b487955: P2 M Ground Theory Heights  Heights Finite Covolume Hermi
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding exists iff forall is Fundamental Domain 0bf96b487955 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding exists iff forall is Fundamental Domain 0bf96b487955 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L49-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L49-L70

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsHaarMeasure]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_exists_iff_forall_isFundamentalDomain_0bf96b487955 (k : ℕ) (U : ℝ → Set G)
    (hU : ∀ t, MeasurableSet (U t)) (hinv : ∀ t, ∀ γ ∈ Γ, ∀ g, γ * g ∈ U t ↔ g ∈ U t)
    (hcov : ∀ g, ∃ n : ℕ, g ∈ U ((n : ℝ) + 1)) (hex : ∃ s, IsFundamentalDomain Γ s μ) :
    (∃ s, IsFundamentalDomain Γ s μ ∧ ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ t : ℝ, 0 < t → μ (s ∩ U t) = C * ENNReal.ofReal (t ^ k)) ↔
    (∀ s, IsFundamentalDomain Γ s μ → μ (s ∩ U 1) < ⊤ ∧
      ∀ t : ℝ, 0 < t → μ (s ∩ U t) = ENNReal.ofReal t ^ k * μ (s ∩ U 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«Unfolding».«exists_iff_forall_isFundamentalDomain» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_exists_iff_forall_isFundamentalDomain_0bf96b487955
