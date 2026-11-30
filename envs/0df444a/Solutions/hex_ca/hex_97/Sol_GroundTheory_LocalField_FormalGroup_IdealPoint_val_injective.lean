-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.IdealPoint.val_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:28:01.688646+00:00
-- url     : https://prove2.me/submissions/49932416-b928-4850-a8b0-5d24dcc5de16

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints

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
open ValuativeRel MvPowerSeries Topology Filter
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] {Ω : Type*} [Field Ω] [ValuativeRel Ω]
variable {F G H : _root_.FormalGroup 𝒪[K]}
open GroundTheory.LocalField.FormalGroup.IdealPoint
namespace GroundTheory.LocalField.FormalGroup.IdealPoint
theorem _root_.solution : Function.Injective (val : IdealPoint Ω F → Ω) := fun _ _ => ext
end GroundTheory.LocalField.FormalGroup.IdealPoint
