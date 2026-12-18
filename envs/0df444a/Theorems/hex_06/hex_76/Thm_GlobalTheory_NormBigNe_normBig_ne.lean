-- Prove2me | Theorems.hex_06.hex_76.Thm_GlobalTheory_NormBigNe_normBig_ne
-- name    : GlobalTheory.NormBigNe.normBig_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:31:47.720105+00:00
-- url     : https://prove2.me/theorems/0676d94f-2b07-51c8-bdaf-18761e39c337
-- title:
--   Norm Big Ne: norm Big ne
-- statement:
--   The Norm Big Ne construction uses the norm Big ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomPairNormNeZero.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomPairNormNeZero.lean#L17-L43

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_96.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLFunctionBottomPair
import Definitions.hex_da.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankSumLeHalfRank
import Definitions.hex_71.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdMassNeZero
import Definitions.hex_18.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockIpSelfRePos
import Definitions.hex_3a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacNormNeZero
import Definitions.hex_a3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairNormNeZero
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_49.hex_c3.Thm_GlobalTheory_AdTh_CcIs_norm
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_AdTh_SerOf_norm
import Theorems.hex_6f.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTwistColumns_TwistFactorAt_norm
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory.SqTop
open GlobalTheory GlobalTheory.NormBigNe

theorem GlobalTheory.NormBigNe.normBig_ne : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → GlobalTheory.SqTop.LNe → GlobalTheory.SqTop.GBig fun {D} _ _ _ G _ _ _ _ =>
  ∀ (δ t0 : ℂ) (i j : Fin D.R.m) t (Q : ℕ) (P P' : GlobalTheory.NormSum.Pair D ⊤ δ t0 Q),
    GlobalTheory.FunObj.SqNum.IsBottom G t i j (GlobalTheory.SqTop.modT G t) P P' → P.norm ≠ 0 := by sorry
