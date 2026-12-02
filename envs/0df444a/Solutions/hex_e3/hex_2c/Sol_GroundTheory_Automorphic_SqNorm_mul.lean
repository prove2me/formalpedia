-- Prove2me | solution 1 for GroundTheory.Automorphic.SqNorm.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:51:23.863173+00:00
-- url     : https://prove2.me/submissions/d343b517-d357-4916-8300-6b9b9dc0d156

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
theorem _root_.solution {s a b : F} (ha : SqNorm s a) (hb : SqNorm s b) : SqNorm s (a * b) := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨z, w, rfl⟩ := hb
  exact ⟨x * z + s * y * w, x * w + y * z, by ring⟩
end SqNorm
end GroundTheory.Automorphic
