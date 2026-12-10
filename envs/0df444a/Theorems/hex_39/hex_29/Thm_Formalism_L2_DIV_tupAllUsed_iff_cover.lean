-- Prove2me | Theorems.hex_39.hex_29.Thm_Formalism_L2_DIV_tupAllUsed_iff_cover
-- name    : Formalism.L2.DIV.tupAllUsed_iff_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:31:19.794542+00:00
-- url     : https://prove2.me/theorems/39297419-e02d-58d3-a8db-e87def68ea6d
-- title:
--   DIV: tup All Used iff cover
-- statement:
--   The DIV construction uses the tup All Used iff cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TupUsed.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TupUsed.lean#L21-L32

import Mathlib
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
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

theorem Formalism.L2.DIV.tupAllUsed_iff_cover (P : RowSideFamily ex) :
    TupAllUsed P ↔ ∀ t : P.T, t = P.A3.A.μ0 ∨ ∃ w, t = (P.A3.indefDown P.S0).μ (D.plEq w) := by sorry
