-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Top_RowT_guard__d71abefb8bf0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:46:19.863243+00:00
-- url     : https://prove2.me/submissions/f2468af1-8322-4061-9897-42801011e555

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_6a.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EtaJUntw
import Theorems.hex_2c.hex_1f.Thm_GlobalTheory_Mem_Top_qGuard_use

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.Mem NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] RowT.grp RowT.fin RowT.alg
open GlobalTheory.Mem.Top.RowT
variable {D : D7} {fr : CharFrame D} {xi : D.what₂.Tup → HChar D.host.E} (r : RowT D fr xi)
namespace GlobalTheory.Mem.Top.RowT
theorem _root_.solution : QGuard r.R₀ := qGuard_use r.guard
end GlobalTheory.Mem.Top.RowT
