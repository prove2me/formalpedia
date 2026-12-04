-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.measurableSet_Pinf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:25.306759+00:00
-- url     : https://prove2.me/submissions/9d1b37b6-5f01-4faa-be01-f439745e4b02

import Definitions.hex_9b.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_IsWeilDatum
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_84.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompactAdele
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory IsDedekindDomain NumberField Topology
open scoped RestrictedProduct Classical
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable (F : Type) [Field F] [NumberField F]
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution : MeasurableSet (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) :=
  ZSpan.fundamentalDomain_measurableSet _
end Formalism.IndefR.PHeisFC
