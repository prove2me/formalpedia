-- Prove2me | Theorems.hex_36.hex_3f.Thm_GlobalTheory_CompanionTheory_PlaneSA_Compact_exists_compact_transport
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Compact.exists_compact_transport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:05:20.923548+00:00
-- url     : https://prove2.me/theorems/363f5160-1a05-50d4-a6ca-beaa0885aaf1
-- title:
--   Compact: exists compact transport
-- statement:
--   The Compact construction uses the exists compact transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionClassNumberFinite.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionClassNumberFinite.lean#L23-L42

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
import Definitions.hex_61.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Compact
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
open scoped NumberField.AdeleRing
attribute [local instance] adeleTensorTopology isModuleTopology_adeleTensor
  isTopologicalRing_adeleTensor t2Space_adeleTensor
set_option maxSynthPendingDepth 1

theorem GlobalTheory.CompanionTheory.PlaneSA.Compact.exists_compact_transport {K D B : Type*} [Field K] [NumberField K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] [Ring B] [Algebra 𝔸[K] B] [TopologicalSpace B] [IsTopologicalRing B]
    [ContinuousSMul 𝔸[K] B] (Φ : 𝔸[K] ⊗[K] D ≃ₐ[𝔸[K]] B) :
    ∃ C : Set Bˣ, IsCompact C ∧ ∀ y : Bˣ, ∃ c ∈ C, ∃ δ : Dˣ, ∃ z : (𝔸[K])ˣ,
      y = c * Units.map (Φ : 𝔸[K] ⊗[K] D →* B) (rationalUnits K D δ) *
        Units.map (Φ : 𝔸[K] ⊗[K] D →* B) (scalarUnits K D z) := by sorry
