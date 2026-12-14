-- Prove2me | solution 2 for Formalism.IndefR.PHeisFC.measurableSet_Pinf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:28:13.344357+00:00
-- url     : https://prove2.me/submissions/cc283122-94a3-48db-a791-56d0210d3455

import Mathlib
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
theorem solution : MeasurableSet (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ZSpan.fundamentalDomain; try unfold mixedEmbedding.latticeBasis; first | fun_prop | continuity | measurability | simp_all | aesop)
