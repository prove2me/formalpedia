-- Prove2me | solution 1 for GroundTheory.Automorphic.SqNorm.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:51:44.739518+00:00
-- url     : https://prove2.me/submissions/826b7c6e-635a-4b88-b438-fc7b300b65d3

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.LocalField ValuativeRel
variable {F : Type*} [Field F]
namespace GroundTheory.Automorphic
namespace SqNorm
theorem _root_.solution {s a : F} (ha : SqNorm s a) : SqNorm s a⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ⟨0, 0, by ring⟩
  obtain ⟨x, y, rfl⟩ := ha
  refine ⟨x / (x ^ 2 - s * y ^ 2), y / (x ^ 2 - s * y ^ 2), ?_⟩
  field_simp
end SqNorm
end GroundTheory.Automorphic
