-- Prove2me | Theorems.hex_47.hex_44.Thm_GroundTheory_LocalField_artinOfEmbedding_algEquiv_comp
-- name    : GroundTheory.LocalField.artinOfEmbedding_algEquiv_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:01:00.204878+00:00
-- url     : https://prove2.me/theorems/4744e112-bb53-5065-a62a-b0cae3f8ad24
-- title:
--   Local Field: artin Of Embedding alg Equiv comp
-- statement:
--   The Local Field construction uses the artin Of Embedding alg Equiv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinAbstractField.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinAbstractField.lean#L85-L94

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
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable {Ω' : Type*} [Field Ω'] [Algebra K Ω'] [IsSepClosure K Ω']

theorem GroundTheory.LocalField.artinOfEmbedding_algEquiv_comp (ε : Ω ≃ₐ[K] Ω') (ι : L →ₐ[K] Ω) :
    artinOfEmbedding ((ε : Ω →ₐ[K] Ω').comp ι) = artinOfEmbedding ι := by sorry
