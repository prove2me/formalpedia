-- Prove2me | Theorems.hex_2d.hex_8c.Thm_GroundTheory_LocalField_artinConductor_eq_codim_add_swanConductor
-- name    : GroundTheory.LocalField.artinConductor_eq_codim_add_swanConductor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:53.039263+00:00
-- url     : https://prove2.me/theorems/2d8cf67b-a665-5b8f-a99c-68f127bd5745
-- title:
--   Local Field: artin Conductor eq codim add swan Conductor
-- statement:
--   The Local Field construction uses the artin Conductor eq codim add swan Conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L313-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L313-L323

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GroundTheory.LocalField.artinConductor_eq_codim_add_swanConductor (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    artinConductor ρ = ((finrank ℂ V -
      finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L 0).subtype)) : ℕ) : ℚ) +
        swanConductor ρ := by sorry
