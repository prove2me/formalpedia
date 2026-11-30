-- Prove2me | Theorems.hex_48.hex_65.Thm_GlobalTheory_T_block_diagonal_minor_vanishing
-- name    : GlobalTheory.T.block_diagonal_minor_vanishing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:56:26.487217+00:00
-- url     : https://prove2.me/theorems/4865d064-1b52-5176-8cc8-259f53310ad7
-- title:
--   T: block diagonal minor vanishing
-- statement:
--   The T construction uses the block diagonal minor vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockDiagonalMinorVanishingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockDiagonalMinorVanishingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.block_diagonal_minor_vanishing : ∀ (R : Type) [CommRing R] (N j : ℕ) (i : Fin N), j ≤ N → (∀ (T h : Matrix (Fin N) (Fin N) R) (I J : Finset (Fin N)), minorIJ (T * h) I J = ∑ I', minorIJ T I I' * minorIJ h I' J) ∧ (∀ (h : Matrix (Fin N) (Fin N) R) (I : Finset (Fin N)), IsBlockDiag j h → ¬ IsStepRows N j i I → minorIJ h I (stepCols N j i) = 0 ∨ stepCols N j i = ∅) ∧ (∀ (h bb : Matrix (Fin N) (Fin N) R) (I : Finset (Fin N)), IsBlockDiag j bb → bb.BlockTriangular id → minorIJ (h * bb) I (stepCols N j i) = minorIJ h I (stepCols N j i) * ∏ c ∈ stepCols N j i, bb c c) ∧ ∀ T h : Matrix (Fin N) (Fin N) R, IsBlockDiag j T → IsBlockDiag j h → IsBlockDiag j (T * h) ∧ detFac j i (T * h) = detFac j i T * detFac j i h := by sorry
