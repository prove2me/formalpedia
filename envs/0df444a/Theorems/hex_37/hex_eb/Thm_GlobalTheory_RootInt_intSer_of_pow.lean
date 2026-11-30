-- Prove2me | Theorems.hex_37.hex_eb.Thm_GlobalTheory_RootInt_intSer_of_pow
-- name    : GlobalTheory.RootInt.intSer_of_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:39:52.148299+00:00
-- url     : https://prove2.me/theorems/37ebdb5f-d0fd-52d5-b0ac-93b3b511aade
-- title:
--   Root Int: int Ser of pow
-- statement:
--   The Root Int construction uses the int Ser of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L27-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L27-L69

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

theorem GlobalTheory.RootInt.intSer_of_pow {N : ℕ} (hN : ‖(N : K)‖ = 1) {s : PowerSeries K}
    (hs0 : PowerSeries.constantCoeff s = 1) (hsN : GlobalTheory.EvenTheta.IntSer (s ^ N)) :
    GlobalTheory.EvenTheta.IntSer s := by sorry
