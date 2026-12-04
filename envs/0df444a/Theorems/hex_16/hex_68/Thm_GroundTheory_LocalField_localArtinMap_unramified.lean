-- Prove2me | Theorems.hex_16.hex_68.Thm_GroundTheory_LocalField_localArtinMap_unramified
-- name    : GroundTheory.LocalField.localArtinMap_unramified
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:41.91195+00:00
-- url     : https://prove2.me/theorems/1668ea12-807d-5708-9b49-ea3a6f62443a
-- title:
--   Local Field: local Artin Map unramified
-- statement:
--   The Local Field construction uses the local Artin Map unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MainTheorem.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MainTheorem.lean#L30-L38

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_79.hex_20.Def_GroundTheory_LocalFields_LocalArtinCompletion
import Definitions.hex_63.hex_ce.Def_GroundTheory_LocalFields_LocalArtinFunctoriality
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois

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
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.localArtinMap_unramified (L : IntermediateField K Ω) (hL : IsUnramifiedSubextension L)
    (x : Kˣ) :
    have := hL.1
    have := hL.isGalois
    restrictAb L (hL.le_maximalUnramifiedExtension.trans maximalUnramifiedExtension_le_maximalAbelianExtension)
      (localArtinMap K Ω x) = unramifiedFrobenius K Ω L ^ ord (x : K) := by sorry
