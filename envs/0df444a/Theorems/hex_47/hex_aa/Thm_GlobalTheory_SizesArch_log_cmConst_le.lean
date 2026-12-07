-- Prove2me | Theorems.hex_47.hex_aa.Thm_GlobalTheory_SizesArch_log_cmConst_le
-- name    : GlobalTheory.SizesArch.log_cmConst_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:39.563137+00:00
-- url     : https://prove2.me/theorems/47aa3f7e-e36f-5f8d-b0fd-e49725eb2ce0
-- title:
--   Sizes Arch: log cm Const le
-- statement:
--   The Sizes Arch construction uses the log cm Const le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCmConstantAddLogDerivativeLeSquareTopBound.lean#L25-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCmConstantAddLogDerivativeLeSquareTopBound.lean#L25-L45

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightOfSizeBound
import Definitions.hex_cf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstants
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCmConstantAddLogDerivativeLeSquareTopBound
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop GlobalTheory.FunObj.SqNum GlobalTheory.CMVal
noncomputable section
open GlobalTheory GlobalTheory.SizesArch
open Formalism.BasicNotions NumberField

theorem GlobalTheory.SizesArch.log_cmConst_le {Φ : Type} [Fintype Φ] (dF d : ℝ) (k : ℕ) (κ : Φ → ℕ) (hdF : 0 < dF) (hd : 1 ≤ d)
    (hk : 1 ≤ k) :
    Real.log (Formalism.PairingDivisionLocalBalance.cmConst dF d k κ) ≤ (((k : ℝ) - 1) / 2) * Real.log dF +
      ∑ τ, Real.log (Real.Gamma ((k : ℝ) + κ τ)) + (Formalism.PairingDivisionLocalBalance.absK κ : ℝ) * 8 := by sorry
