-- Prove2me | solution 1 for Formalism.L2.N.ExtNRows3.finrank_Mj_of_pin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:17:11.559897+00:00
-- url     : https://prove2.me/submissions/656ccd25-b72c-435b-a2ef-4c66f56a72ab

import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Definitions.hex_17.hex_25.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExtNRowsGen
import Definitions.hex_ad.hex_2d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_BaseRowsEqRecordRows
import Theorems.hex_de.hex_92.Thm_Formalism_L2_N_ExtNRows3_finrank_Mj_eq_dW
import Theorems.hex_01.hex_26.Thm_Formalism_L2_N_ExtNRows3_dW_eq_D
import Theorems.hex_6d.hex_78.Thm_Formalism_L2_N_ExtNRows3_base_rows_eq_record_rows
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
include hp hL h
namespace Formalism.L2.N.ExtNRows3
theorem _root_.solution : ∀ j, 1 ≤ j → j ≤ D.R.m → finrank ℂ (D.what₂.Mj j) = D.what₂.D0 := by
  intro j h1 h2
  have hM := finrank_Mj_eq_dW P ⟨j - 1, by omega⟩
  have hj : ((⟨j - 1, by omega⟩ : Fin D.R.m) : ℕ) + 1 = j := by
    show j - 1 + 1 = j
    omega
  rw [hj] at hM
  rw [hM, dW_eq_D P h, base_rows_eq_record_rows T P hp hL h]
end Formalism.L2.N.ExtNRows3
