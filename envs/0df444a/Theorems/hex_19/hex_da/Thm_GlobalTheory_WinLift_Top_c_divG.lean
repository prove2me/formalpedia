-- Prove2me | Theorems.hex_19.hex_da.Thm_GlobalTheory_WinLift_Top_c_divG
-- name    : GlobalTheory.WinLift.Top.c_divG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:50:33.515609+00:00
-- url     : https://prove2.me/theorems/19dac3cd-a1b3-5914-a1fb-be7e04b9335c
-- title:
--   Top: c div G
-- statement:
--   The Top construction uses the c div G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WindowLiftToFontaineAinfMatrices.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WindowLiftToFontaineAinfMatrices.lean#L41-L41

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinf
import Definitions.hex_24.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusXiEqPMulUnitStatement
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobeniusStatement
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_84.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTauStatement
import Definitions.hex_6f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameInvariantEqZeroOfTauDvdStatement
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Definitions.hex_11.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMatrixLiftModTauAinfStatement
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentInvTransposeBlockFrobeniusAinfOfFrameStatement
import Definitions.hex_77.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentBlockFrobeniusXiAinfOfFrameBlockPStatement
import Definitions.hex_20.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSolutionOfApproxModPhiXiMuStatement
import Definitions.hex_80.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdLiftOfFrameMatrixEquationStatement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftSolvesModFrobXiMuStatement
import Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeLiftSolvesModFrobXiMuStatement
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobXiEigenvectorEqOfFrameImageEqStatement
import Definitions.hex_4a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionCongrEqTransposeMulStatement
import Definitions.hex_bc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionMulCongrGmTransposeStatement
import Definitions.hex_88.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WindowLiftToFontaineAinfMatrices
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WinLift GlobalTheory.WinLift.Top

theorem GlobalTheory.WinLift.Top.c_divG : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (d k h : ℕ) (V : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)) (G0 : Matrix (Fin d ⊕ Fin k) (Fin h) (Ainf p O)), (∀ i m, Sandwich.mu ε ∣ (V * blk d k (p : Ainf p O) 1 * G0.map WittVector.frobenius - (p : Ainf p O) • G0) i m) → (∀ j m, WittVector.fontaineTheta O p (G0 (Sum.inr j) m) = 0) → ∀ i m, WittVector.frobenius (xi ε) * Sandwich.mu ε ∣ (V * blk d k (WittVector.frobenius (xi ε)) 1 * G0.map WittVector.frobenius) i m - WittVector.frobenius (xi ε) * G0 i m := by sorry
