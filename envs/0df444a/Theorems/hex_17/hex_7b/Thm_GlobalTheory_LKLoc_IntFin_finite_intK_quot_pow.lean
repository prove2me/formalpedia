-- Prove2me | Theorems.hex_17.hex_7b.Thm_GlobalTheory_LKLoc_IntFin_finite_intK_quot_pow
-- name    : GlobalTheory.LKLoc.IntFin.finite_intK_quot_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:33:05.985302+00:00
-- url     : https://prove2.me/theorems/177baadf-5544-5bb6-8d67-1cd3ca490145
-- title:
--   Int Fin: finite int K quot pow
-- statement:
--   The Int Fin construction uses the finite int K quot pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePadicIntegersQuotPrimePowOfFiniteDim.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePadicIntegersQuotPrimePowOfFiniteDim.lean#L10-L19

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_a2.hex_1d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerLatticeA
import Definitions.hex_14.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicIntegersQuotPrimePowOfFiniteDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKLoc GlobalTheory.LKLoc.IntFin

theorem GlobalTheory.LKLoc.IntFin.finite_intK_quot_pow : ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] L] (m : ℕ),
    Finite (GlobalTheory.LKLoc.intK p L ⧸ Ideal.span {(p : GlobalTheory.LKLoc.intK p L) ^ m}) := by sorry
