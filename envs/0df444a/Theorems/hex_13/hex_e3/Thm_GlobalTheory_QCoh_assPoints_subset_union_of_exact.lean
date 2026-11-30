-- Prove2me | Theorems.hex_13.hex_e3.Thm_GlobalTheory_QCoh_assPoints_subset_union_of_exact
-- name    : GlobalTheory.QCoh.assPoints_subset_union_of_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:19:14.004258+00:00
-- url     : https://prove2.me/theorems/13e3fb85-dd0f-44a4-807d-23b3c228dd1b
-- title:
--   QCoh: ass Points subset union of exact
-- statement:
--   The QCoh construction uses the ass Points subset union of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TopologicalKrullDimLeOfIrreducibleCloseds.lean#L815-L818
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TopologicalKrullDimLeOfIrreducibleCloseds.lean#L815-L818

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}

theorem GlobalTheory.QCoh.assPoints_subset_union_of_exact {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f] :
    assPoints S.X₂ ⊆ assPoints S.X₁ ∪ assPoints S.X₃ := by sorry
