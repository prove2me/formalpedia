-- Prove2me | solution 1 for GlobalTheory.T.liftWeightRho_entries_le_floor_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T04:59:47.544616+00:00
-- url     : https://prove2.me/submissions/a8877741-8938-4f6f-aa7c-b2e666081efa

import Mathlib
import Definitions.hex_24.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntriesLeFloorHeight
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightCombinatorialDataULeUZero
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntriesLeFloorHeightStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_10.hex_f2.Thm_GlobalTheory_ExpTie_Lift_wts_U_le_h0_of_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D) (P5 : Formalism.BasicNotions.ParameterChoice' D L) (j : Fin D.R.m) (τ : D.what₂.Tau), (GlobalTheory.ExpTie.parOf L j).Large → GlobalTheory.ExpTie.Lift.ValsAt L j τ → ∀ a, a < (GlobalTheory.ExpTie.parOf L j).Nr → (GlobalTheory.ExpTie.Lift.wts L j).U (GlobalTheory.ExpTie.parOf L j) τ a ≤ (Formalism.CohomologicalDescent.ShortWeightBounds.h0 (GlobalTheory.ExpTie.parOf L j) : ℤ) := by
  first | exact @GlobalTheory.ExpTie.Lift.wts_U_le_h0_of_large | exact GlobalTheory.ExpTie.Lift.wts_U_le_h0_of_large | (intros; apply GlobalTheory.ExpTie.Lift.wts_U_le_h0_of_large <;> assumption)
end _root_.GlobalTheory.T
