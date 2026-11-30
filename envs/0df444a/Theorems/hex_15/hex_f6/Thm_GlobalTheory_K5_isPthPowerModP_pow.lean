-- Prove2me | Theorems.hex_15.hex_f6.Thm_GlobalTheory_K5_isPthPowerModP_pow
-- name    : GlobalTheory.K5.isPthPowerModP_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:16.592062+00:00
-- url     : https://prove2.me/theorems/15f6e8b2-dd68-5afb-b503-d814f2111bc8
-- title:
--   K5: is Pth Power Mod P pow
-- statement:
--   The K5 construction uses the is Pth Power Mod P pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusSurjectiveModPrimeCyclotomicKummerTower.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusSurjectiveModPrimeCyclotomicKummerTower.lean#L39-L40

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_68.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModPStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusSurjectiveModPrimeCyclotomicKummerTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) {p : ℕ}

theorem GlobalTheory.K5.isPthPowerModP_pow {y : A} (hy : y ∈ S) : IsPowModP S p (y ^ p) := by sorry
