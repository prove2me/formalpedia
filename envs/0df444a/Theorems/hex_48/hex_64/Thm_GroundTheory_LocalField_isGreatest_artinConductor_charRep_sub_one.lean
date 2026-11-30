-- Prove2me | Theorems.hex_48.hex_64.Thm_GroundTheory_LocalField_isGreatest_artinConductor_charRep_sub_one
-- name    : GroundTheory.LocalField.isGreatest_artinConductor_charRep_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:49.641259+00:00
-- url     : https://prove2.me/theorems/4864543f-51b8-594f-9507-ff675a586a93
-- title:
--   Local Field: is Greatest artin Conductor char Rep sub one
-- statement:
--   The Local Field construction uses the is Greatest artin Conductor char Rep sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L30-L67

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

theorem GroundTheory.LocalField.isGreatest_artinConductor_charRep_sub_one (ψ : (L ≃ₐ[K] L) →* ℂˣ) (hψ : ψ ≠ 1) :
    IsGreatest {v : ℝ | ¬ upperRamificationGroup K L v ≤ ψ.ker}
      ((artinConductor (charRep ψ) : ℝ) - 1) := by sorry
