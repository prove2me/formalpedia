-- Prove2me | Theorems.hex_0c.hex_5e.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_hform_col
-- name    : GlobalTheory.CompanionTheory.SaGen.CompactField.hform_col
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:12:56.607141+00:00
-- url     : https://prove2.me/theorems/0c5e365f-f41d-5897-bd41-e0b8679ec3ed
-- title:
--   Compact Field: hform col
-- statement:
--   The Compact Field construction uses the hform col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnisotropicUnitaryGroupCompact.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnisotropicUnitaryGroupCompact.lean#L77-L81

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_97.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompact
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

theorem GlobalTheory.CompanionTheory.SaGen.CompactField.hform_col {M : ℕ} (c : R →+* R) (J g : Matrix (Fin M) (Fin M) R) (j : Fin M) :
    Formalism.UG.hform c J (fun i => g i j) (fun i => g i j) = (Formalism.UG.cT c g * J * g) j j := by sorry
