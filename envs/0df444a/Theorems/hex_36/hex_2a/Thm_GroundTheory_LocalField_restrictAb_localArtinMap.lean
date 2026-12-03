-- Prove2me | Theorems.hex_36.hex_2a.Thm_GroundTheory_LocalField_restrictAb_localArtinMap
-- name    : GroundTheory.LocalField.restrictAb_localArtinMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:04:31.909438+00:00
-- url     : https://prove2.me/theorems/362a1d3c-5a08-5f1c-9703-812df1fb1a28
-- title:
--   Local Field: restrict Ab local Artin Map
-- statement:
--   The Local Field construction uses the restrict Ab local Artin Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinMap.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinMap.lean#L43-L48

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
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
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.restrictAb_localArtinMap (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] (x : Kˣ) :
    restrictAb L (le_maximalAbelianExtension L) (localArtinMap K Ω x) =
      (localReciprocityAbelian L).symm (x : Kˣ ⧸ (normUnits K L).range) := by sorry
