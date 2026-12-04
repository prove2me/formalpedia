-- Prove2me | Theorems.hex_2c.hex_ed.Thm_GroundTheory_LocalField_exists_nat_artinConductor_charRep_eq
-- name    : GroundTheory.LocalField.exists_nat_artinConductor_charRep_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:31:39.420243+00:00
-- url     : https://prove2.me/theorems/2ced8992-83a9-52d1-a1f4-ff699339db00
-- title:
--   Local Field: exists nat artin Conductor char Rep eq
-- statement:
--   The Local Field construction uses the exists nat artin Conductor char Rep eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L213-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L213-L238

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.LocalField.exists_nat_artinConductor_charRep_eq [IsGalois K L] (ψ : (L ≃ₐ[K] L) →* ℂˣ) :
    ∃ n : ℕ, artinConductor (charRep ψ) = n := by sorry
