-- Prove2me | Theorems.hex_1a.hex_9d.Thm_GroundTheory_LocalField_apply_mem_maximalUnramifiedExtension_of_vle
-- name    : GroundTheory.LocalField.apply_mem_maximalUnramifiedExtension_of_vle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:44.631797+00:00
-- url     : https://prove2.me/theorems/1a9de8f8-c38b-5849-bec9-78f7103cc5f8
-- title:
--   Local Field: apply mem maximal Unramified Extension of vle
-- statement:
--   The Local Field construction uses the apply mem maximal Unramified Extension of vle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L241-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L241-L253

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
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
open ValuativeRel
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
  (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
include he hε

theorem GroundTheory.LocalField.apply_mem_maximalUnramifiedExtension_of_vle {y : Ω}
    (hy : y ∈ maximalUnramifiedExtension K Ω) : ε y ∈ maximalUnramifiedExtension K' Ω' := by sorry
