-- Prove2me | solution 1 for GroundTheory.LocalField.normGroupOrderIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:19:02.996158+00:00
-- url     : https://prove2.me/submissions/4b18145f-f557-4ab8-aa31-99aae8fedbd8

import Mathlib
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence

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
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (L : finiteAbelianExtensions K Ω) :
    (OrderDual.ofDual (normGroupOrderIso K Ω L)).1 =
      (have := L.2.1; (normUnits K (L : IntermediateField K Ω)).range) :=
  rfl
end GroundTheory.LocalField
