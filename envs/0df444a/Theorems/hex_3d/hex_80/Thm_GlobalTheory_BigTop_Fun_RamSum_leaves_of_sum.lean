-- Prove2me | Theorems.hex_3d.hex_80.Thm_GlobalTheory_BigTop_Fun_RamSum_leaves_of_sum
-- name    : GlobalTheory.BigTop.Fun.RamSum.leaves_of_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:04:24.347204+00:00
-- url     : https://prove2.me/theorems/3d8044e9-4b21-5c76-85c1-cf95f35833ac
-- title:
--   Ram Sum: leaves of sum
-- statement:
--   The Ram Sum construction uses the leaves of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsSeventhEstimate.lean#L39-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsSeventhEstimate.lean#L39-L68

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.RamSum

theorem GlobalTheory.BigTop.Fun.RamSum.leaves_of_sum {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
    (O : FunData K Df) (C b : ℝ) (hL : 0 ≤ Real.log b) (h0 : O.sv0 ∈ O.S0) (hq : ∀ q ∈ O.S0, IsPrimePow (O.qq q))
    (hS : ∑ q ∈ O.S0, Real.log (O.qq q) ≤ 21 * (O.f * Real.log b)) (hc : ∀ q ∈ O.S0, O.cc q ≤ 2)
    (hP : 42 * (O.f * Real.log b) ≤ O.PPF C b) : PrimePowerModuliSumBound O C b ∧ LeafCS O b := by sorry
