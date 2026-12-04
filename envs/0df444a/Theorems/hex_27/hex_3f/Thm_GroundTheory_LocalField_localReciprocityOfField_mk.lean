-- Prove2me | Theorems.hex_27.hex_3f.Thm_GroundTheory_LocalField_localReciprocityOfField_mk
-- name    : GroundTheory.LocalField.localReciprocityOfField_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:49.468722+00:00
-- url     : https://prove2.me/theorems/273f9455-e3eb-5c39-852a-13927e71362e
-- title:
--   Local Field: local Reciprocity Of Field mk
-- statement:
--   The Local Field construction uses the local Reciprocity Of Field mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinAbstractField.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinAbstractField.lean#L151-L154

import Mathlib
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_53.Def_GroundTheory_LocalFields_LocalArtinAbstractField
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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

theorem GroundTheory.LocalField.localReciprocityOfField_mk (x : Kˣ) :
    localReciprocityOfField (K := K) (L := L) (x : Kˣ ⧸ (normUnits K L).range) =
      localArtinMapOfField K L x := by sorry
