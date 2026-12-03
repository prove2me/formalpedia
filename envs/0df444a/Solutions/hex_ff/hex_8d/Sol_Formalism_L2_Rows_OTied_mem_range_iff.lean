-- Prove2me | solution 1 for Formalism.L2.Rows.OTied.mem_range_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:09:00.839246+00:00
-- url     : https://prove2.me/submissions/82f1d2d0-fa12-4e1b-9b64-ffb68c0b6cdf

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
open Formalism.L2.Rows.OTied
variable {D : D7} {T : HostTied D} {C : CharFrame D} (X : OTied D T C)
namespace Formalism.L2.Rows.OTied
theorem _root_.solution (x : Qb) : x ∈ (toQb D T).range ↔ x ∈ OsQ (KsQ D T C X.pieces) := by
  rw [RingHom.mem_range]
  exact X.range x
end Formalism.L2.Rows.OTied
