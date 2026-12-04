-- Prove2me | solution 1 for Formalism.L2.N.ExtNRows3.Ep_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:32:18.983511+00:00
-- url     : https://prove2.me/submissions/89c9cbf3-c336-470c-adaa-d7c18e8c7e60

import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Definitions.hex_17.hex_25.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExtNRowsGen
import Definitions.hex_ad.hex_2d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_BaseRowsEqRecordRows
import Theorems.hex_78.hex_8c.Thm_Formalism_L2_N_ExtNRows3_wf0
import Theorems.hex_5e.hex_09.Thm_Formalism_L2_Indef_IndefRows_Ep_decomp
import Theorems.hex_6a.hex_a5.Thm_P2M_Formalism_L2_Indef_Examples__four_wf0_f09ec81eba5b
import Theorems.hex_12.hex_4b.Thm_P2M_Formalism_L2_Indef_Examples__three_wf0_e39c78b3882a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Module
open Formalism Formalism.L2 Formalism.L2.N Formalism.L2.N.ExtNRows3
open Formalism.L2.N.ExtNRows
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
variable (T : TiedDataSK ex) (P : RowSideFamily ex) (hp : RowSideDetermined T P) (hL : RowsHoldLam3 P) (h : RowsHold0_3 P)
include h
namespace Formalism.L2.N.ExtNRows3
theorem _root_.solution : iSupIndep P.S0.Ep ∧ (⨆ p, P.S0.Ep p) = ⊤ := by
  obtain ⟨R0, hR0⟩ := h.rows0
  exact hR0 ▸ R0.Ep_decomp (wf0 P h)
end Formalism.L2.N.ExtNRows3
