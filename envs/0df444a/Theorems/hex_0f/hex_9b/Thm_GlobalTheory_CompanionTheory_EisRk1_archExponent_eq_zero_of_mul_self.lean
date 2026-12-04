-- Prove2me | Theorems.hex_0f.hex_9b.Thm_GlobalTheory_CompanionTheory_EisRk1_archExponent_eq_zero_of_mul_self
-- name    : GlobalTheory.CompanionTheory.EisRk1.archExponent_eq_zero_of_mul_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:13.094967+00:00
-- url     : https://prove2.me/theorems/0f9b03b7-c427-5ed0-9674-9e4f1488702d
-- title:
--   Eis Rk1: arch Exponent eq zero of mul self
-- statement:
--   The Eis Rk1 construction uses the arch Exponent eq zero of mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchExponentEqZeroOfMulSelf.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchExponentEqZeroOfMulSelf.lean#L9-L13

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_7c.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchExponentEqZeroOfMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1

theorem GlobalTheory.CompanionTheory.EisRk1.archExponent_eq_zero_of_mul_self {K : Type _} [Field K] [NumberField K]
    (w : InfinitePlace K) {μ : HeckeCharacter K} (hμ : μ * μ = 1) : archExponent w μ = 0 := by sorry
