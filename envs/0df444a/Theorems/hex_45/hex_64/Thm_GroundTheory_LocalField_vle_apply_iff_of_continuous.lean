-- Prove2me | Theorems.hex_45.hex_64.Thm_GroundTheory_LocalField_vle_apply_iff_of_continuous
-- name    : GroundTheory.LocalField.vle_apply_iff_of_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:21:38.471127+00:00
-- url     : https://prove2.me/theorems/4564130b-6982-5ba2-b3f9-bc199f653a34
-- title:
--   Local Field: vle apply iff of continuous
-- statement:
--   The Local Field construction uses the vle apply iff of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L364-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L364-L374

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
open Filter Topology

theorem GroundTheory.LocalField.vle_apply_iff_of_continuous (e : K ≃+* K') (hc : Continuous e) (hc' : Continuous e.symm)
    (x y : K) : e x ≤ᵥ e y ↔ x ≤ᵥ y := by sorry
