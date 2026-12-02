-- Prove2me | solution 1 for GroundTheory.Automorphic.sqNorm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:51:57.99327+00:00
-- url     : https://prove2.me/submissions/7403048a-053a-4f92-8d51-a42e13bb651a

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
theorem _root_.solution (s : F) (x : F) : SqNorm s (x ^ 2) := ⟨x, 0, by ring⟩
end GroundTheory.Automorphic
