-- Prove2me | Theorems.hex_32.hex_bf.Thm_GlobalTheory_SiegelSet_exists_cover
-- name    : GlobalTheory.SiegelSet.exists_cover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:08:12.430978+00:00
-- url     : https://prove2.me/theorems/32bfd64a-06cb-5bd9-99f7-48d40b860747
-- title:
--   Siegel Set: exists cover
-- statement:
--   The Siegel Set construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsSmoothModerateOfIsAutFunSm.lean#L356-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsSmoothModerateOfIsAutFunSm.lean#L356-L373

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ENNReal ContDiff
open GlobalTheory GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.SiegelSet.exists_cover (hP : GlobalTheory.Published.SiegelSetUnitary) (h : IsCMExt F E σ) (hJ : IsHermND σ J) :
    ∃ S : Set (GAd σ J), IsClosed S ∧ (∀ g, ∃ γ ∈ ratPts σ J, ∃ s ∈ S, g = γ * s) ∧
      (∃ C : Set (GFin σ J), IsCompact C ∧ ∀ s ∈ S, projFin σ J s ∈ C) ∧
      (∀ μ : Measure (GAd σ J), μ.IsHaarMeasure → μ S < ⊤) ∧
      ∀ φ : GAd σ J → ℂ, IsSmoothModerate σ J φ → IsCuspidal σ J φ → ∀ N : ℕ,
        (∃ C : ℝ, ∀ g ∈ S, ‖φ g‖ * (height σ J g : ℝ) ^ N ≤ C) ∧
        ∀ μ : Measure (GAd σ J), μ.IsHaarMeasure → IntegrableOn (fun g => ‖φ g‖ * (height σ J g : ℝ) ^ N) S μ := by sorry
