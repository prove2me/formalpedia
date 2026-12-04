-- Prove2me | solution 1 for Formalism.L2.Rows.RowSideDetermined.period_function_at_subspaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:55:58.690565+00:00
-- url     : https://prove2.me/submissions/73a5b678-2dce-41f8-99bf-397ff9450c92

import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_PairingConditionOfInverseMatrixIdentity
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_eb.hex_62.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPinD
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.L2.DIV Formalism.L2.Indef
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
attribute [instance] RowSideFamily.grp RowSideFamily.fin
variable {ex : Extra D L hT Gi Gl Kc Y cX}
namespace Formalism.L2.Rows
namespace RowSideDetermined
theorem _root_.solution {T : TiedDataSK ex} {P : RowSideFamily ex} (h : RowSideDetermined T P) : HEq (h.periodOfSubspaces P.Zs) P.Sp :=
  (Classical.choose_spec (Classical.choose_spec h.faces)).2
end RowSideDetermined
end Formalism.L2.Rows
