-- Prove2me | Theorems.hex_33.hex_69.Thm_GlobalTheory_RootInt_intSer_pow
-- name    : GlobalTheory.RootInt.intSer_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:01:54.232122+00:00
-- url     : https://prove2.me/theorems/33693820-ac08-4734-8ea9-7d05cf24c7e4
-- title:
--   Root Int: int Ser pow
-- statement:
--   The Root Int construction uses the int Ser pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L18-L25

import Mathlib
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_2c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesCoeffNormLeOneRootCoprimePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RootInt
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.RootInt.intSer_pow {f : PowerSeries K} (hf : GlobalTheory.EvenTheta.IntSer f) (N : ℕ) :
    GlobalTheory.EvenTheta.IntSer (f ^ N) := by sorry
