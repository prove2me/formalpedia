-- Prove2me | Theorems.hex_42.hex_b9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaWeightHeightConstants_ThetaWeight_size_nsmul_le
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight.size_nsmul_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:17:58.06399+00:00
-- url     : https://prove2.me/theorems/42b951bb-b2c9-5616-90f2-62432ae7e93d
-- title:
--   Theta Weight: size nsmul le
-- statement:
--   The Theta Weight construction uses the size nsmul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean#L162-L169

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
open Formalism.BasicNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight
variable {D : D7} {j : Lift D.R}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.ThetaWeight.size_nsmul_le (N : ℕ) (hN : 1 ≤ N) (G : ThetaWeight D j) :
    (G.nsmul N).size ≤ N * G.size := by sorry
