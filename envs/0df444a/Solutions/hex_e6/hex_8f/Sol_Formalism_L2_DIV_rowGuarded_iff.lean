-- Prove2me | solution 1 for Formalism.L2.DIV.rowGuarded_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:48:54.923205+00:00
-- url     : https://prove2.me/submissions/a2ec1a5b-d592-418f-a5a6-e105fa068f4c

import Mathlib
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Theorems.hex_ac.hex_52.Thm_Formalism_L2_DIV_lift_invariant_span_used_of
import Theorems.hex_16.hex_02.Thm_Formalism_L2_DIV_lift_invariant_span_of_used
import Theorems.hex_27.hex_6e.Thm_Formalism_L2_DIV_thThetaG_of
import Theorems.hex_71.hex_7b.Thm_Formalism_L2_DIV_thTheta_of_G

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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Rows Formalism.L2.Indef
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
variable {P : RowSideFamily ex}
namespace Formalism.L2.DIV
theorem _root_.solution (hU : TupAllUsed P) : LiftInvariantSpan P ∧ ThTheta P ↔ RationalLiftSpanAtUsedTuples P ∧ ThThetaG P := ⟨fun h => ⟨lift_invariant_span_used_of h.1, thThetaG_of h.2⟩, fun h => ⟨lift_invariant_span_of_used hU h.1, thTheta_of_G hU h.2⟩⟩
end Formalism.L2.DIV
