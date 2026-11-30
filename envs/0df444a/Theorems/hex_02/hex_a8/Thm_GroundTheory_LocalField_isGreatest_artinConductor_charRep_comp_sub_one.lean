-- Prove2me | Theorems.hex_02.hex_a8.Thm_GroundTheory_LocalField_isGreatest_artinConductor_charRep_comp_sub_one
-- name    : GroundTheory.LocalField.isGreatest_artinConductor_charRep_comp_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:46.632617+00:00
-- url     : https://prove2.me/theorems/02a8eb78-5c43-5460-924a-0e78317de66a
-- title:
--   Local Field: is Greatest artin Conductor char Rep comp sub one
-- statement:
--   The Local Field construction uses the is Greatest artin Conductor char Rep comp sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L101-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L101-L120

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
  {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M]

theorem GroundTheory.LocalField.isGreatest_artinConductor_charRep_comp_sub_one (r : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M))
    (hr : ∀ v, (upperRamificationGroup K L v).map r = upperRamificationGroup K M v)
    (ψ : (M ≃ₐ[K] M) →* ℂˣ) (hψ : Function.Injective ψ) (hM : Nontrivial (M ≃ₐ[K] M)) :
    IsGreatest {v : ℝ | upperRamificationGroup K M v ≠ ⊥}
      ((artinConductor (charRep (ψ.comp r)) : ℝ) - 1) := by sorry
