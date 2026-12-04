-- Prove2me | solution 1 for GroundTheory.LocalField.localArtinMapOfField_eq_artinOfEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:55:52.721305+00:00
-- url     : https://prove2.me/submissions/f1c60307-f397-44e0-9eed-a067666e95ee

import Mathlib
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_53.Def_GroundTheory_LocalFields_LocalArtinAbstractField
import Theorems.hex_cd.hex_c5.Thm_GroundTheory_LocalField_artinOfEmbedding_eq
import Theorems.hex_47.hex_44.Thm_GroundTheory_LocalField_artinOfEmbedding_algEquiv_comp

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
namespace GroundTheory.LocalField
theorem _root_.solution {Ω : Type*} [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] (ι : L →ₐ[K] Ω) : localArtinMapOfField K L = artinOfEmbedding ι := by
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  let ε : SeparableClosure K ≃ₐ[K] Ω := IsSepClosure.equiv K (SeparableClosure K) Ω
  rw [localArtinMapOfField, ← artinOfEmbedding_algEquiv_comp ε]
  exact artinOfEmbedding_eq _ _
end GroundTheory.LocalField
