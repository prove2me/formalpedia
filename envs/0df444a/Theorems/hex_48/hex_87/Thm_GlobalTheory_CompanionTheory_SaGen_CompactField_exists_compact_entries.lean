-- Prove2me | Theorems.hex_48.hex_87.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_exists_compact_entries
-- name    : GlobalTheory.CompanionTheory.SaGen.CompactField.exists_compact_entries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:12:52.626804+00:00
-- url     : https://prove2.me/theorems/48870b99-77c1-57b4-9596-7003e75119e2
-- title:
--   Compact Field: exists compact entries
-- statement:
--   The Compact Field construction uses the exists compact entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnisotropicUnitaryGroupCompact.lean#L83-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnisotropicUnitaryGroupCompact.lean#L83-L138

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_97.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactField
variable {K R : Type} [NontriviallyNormedField K] [ProperSpace K] [CommRing R] [Algebra K R] [Module.Finite K R]
  [TopologicalSpace R] [IsModuleTopology K R]

theorem GlobalTheory.CompanionTheory.SaGen.CompactField.exists_compact_entries {M : ℕ} (c : R →+* R) (hc : ∀ t : K, c (algebraMap K R t) = algebraMap K R t)
    (J : Matrix (Fin M) (Fin M) R) (hne : ∀ u : Fin M → R, u ≠ 0 → Formalism.UG.hform c J u u ≠ 0) :
    ∃ C : Set R, IsCompact C ∧
      ∀ g : Matrix (Fin M) (Fin M) R, Formalism.UG.cT c g * J * g = J → ∀ i j, g i j ∈ C := by sorry
