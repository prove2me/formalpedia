-- Prove2me | Theorems.hex_32.hex_3b.Thm_GroundTheory_LocalField_exists_nat_swanConductor_eq_of_artinConductor_eq
-- name    : GroundTheory.LocalField.exists_nat_swanConductor_eq_of_artinConductor_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:58:56.173637+00:00
-- url     : https://prove2.me/theorems/323b7aaf-0072-586a-b257-07c2bbf01adb
-- title:
--   Local Field: exists nat swan Conductor eq of artin Conductor eq
-- statement:
--   The Local Field construction uses the exists nat swan Conductor eq of artin Conductor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L69-L80

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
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

theorem GroundTheory.LocalField.exists_nat_swanConductor_eq_of_artinConductor_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V) {n : ℕ}
    (hn : artinConductor ρ = n) : ∃ k : ℕ, swanConductor ρ = k := by sorry
