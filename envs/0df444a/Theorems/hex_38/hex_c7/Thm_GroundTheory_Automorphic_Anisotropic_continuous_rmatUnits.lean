-- Prove2me | Theorems.hex_38.hex_c7.Thm_GroundTheory_Automorphic_Anisotropic_continuous_rmatUnits
-- name    : GroundTheory.Automorphic.Anisotropic.continuous_rmatUnits
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:12.667369+00:00
-- url     : https://prove2.me/theorems/38c70bfc-6904-54e6-ac53-9f056c731a81
-- title:
--   Anisotropic: continuous rmat Units
-- statement:
--   The Anisotropic construction uses the continuous rmat Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivisionCompact.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivisionCompact.lean#L85-L87

import Mathlib
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
attribute [local instance] adeleTensorTopology
attribute [local instance] isModuleTopology_adeleTensor
attribute [local instance] isTopologicalRing_adeleTensor
variable {K D}
variable [FiniteDimensional K D] {d : ℕ} (b : Basis (Fin d) K D)
attribute [local instance] t2Space_adeleTensor

theorem GroundTheory.Automorphic.Anisotropic.continuous_rmatUnits : Continuous (rmatUnits b 𝔸[K]) := by sorry
