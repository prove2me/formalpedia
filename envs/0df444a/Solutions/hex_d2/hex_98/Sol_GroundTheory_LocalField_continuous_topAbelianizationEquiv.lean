-- Prove2me | solution 1 for GroundTheory.LocalField.continuous_topAbelianizationEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:06.514251+00:00
-- url     : https://prove2.me/submissions/842234c1-0900-4b02-aa3d-6315c09dc1e1

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Theorems.hex_94.hex_4a.Thm_GroundTheory_LocalField_Abstract_continuous_topologicalAbelianizationMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution : Continuous (topAbelianizationEquiv K Ω) :=
  continuous_topologicalAbelianizationMap (topSubtype K Ω) continuous_topSubtype
end GroundTheory.LocalField
