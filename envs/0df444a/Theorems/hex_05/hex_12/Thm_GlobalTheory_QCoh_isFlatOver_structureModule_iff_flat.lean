-- Prove2me | Theorems.hex_05.hex_12.Thm_GlobalTheory_QCoh_isFlatOver_structureModule_iff_flat
-- name    : GlobalTheory.QCoh.isFlatOver_structureModule_iff_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:18:50.526212+00:00
-- url     : https://prove2.me/theorems/0512a5b1-c906-5f88-9b3a-5499ee569940
-- title:
--   QCoh: is Flat Over structure Module iff flat
-- statement:
--   The QCoh construction uses the is Flat Over structure Module iff flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TopologicalKrullDimLeOfIrreducibleCloseds.lean#L1366-L1373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TopologicalKrullDimLeOfIrreducibleCloseds.lean#L1366-L1373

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
variable {R : Type*} [CommRing R] (ρ : R →+* Γ(X, ⊤))
variable {ρ}

theorem GlobalTheory.QCoh.isFlatOver_structureModule_iff_flat {R : CommRingCat.{u}} (f : X ⟶ Spec R) :
    IsFlatOver (structureModule X) (structureRingHom f) ↔ Flat f := by sorry
