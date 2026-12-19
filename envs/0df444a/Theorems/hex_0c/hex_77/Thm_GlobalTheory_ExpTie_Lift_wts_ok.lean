-- Prove2me | Theorems.hex_0c.hex_77.Thm_GlobalTheory_ExpTie_Lift_wts_ok
-- name    : GlobalTheory.ExpTie.Lift.wts_ok
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T22:22:43.147114+00:00
-- url     : https://prove2.me/theorems/0c7735a3-a157-5c22-9588-75a9929f1841
-- title:
--   Lift: wts ok
-- statement:
--   The Lift construction uses the wts ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLambdaShiftNonneg.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLambdaShiftNonneg.lean#L23-L40

import Mathlib
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightCombinatorialDataULeUZero
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPointsStatement
import Definitions.hex_72.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsBoundStatement
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntryValuesStatement
import Definitions.hex_b1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoBlockConstantCentredStatement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoWindowContainsCloudStatement
import Definitions.hex_d7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoLowsDistanceBoundsStatement
import Definitions.hex_4a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoThickPlaceCentreWindowStatement
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoNonThickPlaceCentreWidthStatement
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntriesLeFloorHeightStatement
import Definitions.hex_68.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLambdaShiftNonneg
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie
open GlobalTheory GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
open Formalism.IndefR.Bridge

theorem GlobalTheory.ExpTie.Lift.wts_ok : GlobalTheory.BigOn.AtPts fun Fm x _ i _ => ∀ j : Fin (Fm.D x i).R.m, ∃ W : Formalism.CohomologicalDescent.ShortWeightBounds.Wts (Fm.D x i).what₂.Tau, W.Ok (GlobalTheory.ExpTie.parOf (Fm.L x i) j) ∧
    (∀ τ, ∃ c : ℤ, ∀ a : Fin (Formalism.IndefR.Links.Vc (Fm.D x i) j).rank,
      (W.lam τ a : ℤ) = (Formalism.IndefR.Bridge.lamLdef (D := Fm.D x i) (Formalism.IndefR.Links.Vc (Fm.D x i) j).rank ((j : ℕ) + 1) τ).w a + c) ∧
    (∀ τ a, a < (GlobalTheory.ExpTie.parOf (Fm.L x i) j).Nr → 0 ≤ W.U (GlobalTheory.ExpTie.parOf (Fm.L x i) j) τ a ∧ W.U (GlobalTheory.ExpTie.parOf (Fm.L x i) j) τ a ≤ (Formalism.CohomologicalDescent.ShortWeightBounds.h0 (GlobalTheory.ExpTie.parOf (Fm.L x i) j) : ℤ)) ∧
    W.T2.card ≤ (Fm.D x i).host.T2.card ∧ W.Sp = Formalism.MainNotions.JumpSetsAlt.excSet (Fm.D x i) := by sorry
