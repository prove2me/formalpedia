-- Prove2me | Theorems.hex_40.hex_21.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_det_mem_of_entries
-- name    : GlobalTheory.CompanionTheory.Twist.FullRank.det_mem_of_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:30.579263+00:00
-- url     : https://prove2.me/theorems/4021e804-b7e6-4d87-824b-a838b6ee50b9
-- title:
--   Full Rank: det mem of entries
-- statement:
--   The Full Rank construction uses the det mem of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L69-L73

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}

theorem GlobalTheory.CompanionTheory.Twist.FullRank.det_mem_of_entries {E : Type} [Field E] (R : Subring E) {a : ℕ}
    (B : Matrix (Fin a) (Fin a) E) (hB : ∀ r s, B r s ∈ R) : B.det ∈ R := by sorry
