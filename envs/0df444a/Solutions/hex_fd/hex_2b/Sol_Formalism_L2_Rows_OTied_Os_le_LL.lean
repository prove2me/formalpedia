-- Prove2me | solution 1 for Formalism.L2.Rows.OTied.Os_le_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:19.692784+00:00
-- url     : https://prove2.me/submissions/ea68573d-46af-4257-acfd-81da28111192

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_ff.hex_8d.Thm_Formalism_L2_Rows_OTied_mem_range_iff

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
theorem _root_.solution (x : Qb) (hx : x ∈ OsQ (KsQ D T C X.pieces)) : x ∈ T.LLQ := by
  obtain ⟨y, hy⟩ := RingHom.mem_range.1 ((X.mem_range_iff x).2 hx)
  show x ∈ T.jLL.toRatAlgHom.fieldRange
  rw [AlgHom.mem_fieldRange]
  exact ⟨D.what₂.OtoLL y, hy⟩
end Formalism.L2.Rows.OTied
