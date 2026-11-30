-- Prove2me | Theorems.hex_08.hex_cd.Thm_GroundTheory_LocalField_differentExponent_eq_sum_toNat
-- name    : GroundTheory.LocalField.differentExponent_eq_sum_toNat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:50.050614+00:00
-- url     : https://prove2.me/theorems/08cdfcb7-b71b-507e-a0bd-7321faecac53
-- title:
--   Local Field: different Exponent eq sum to Nat
-- statement:
--   The Local Field construction uses the different Exponent eq sum to Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L211-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L211-L217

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
variable [IsGalois K L]

theorem GroundTheory.LocalField.differentExponent_eq_sum_toNat [DecidableEq (L ≃ₐ[K] L)] :
    differentExponent K L =
      ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (lowerIndex K L σ).toNat := by sorry
