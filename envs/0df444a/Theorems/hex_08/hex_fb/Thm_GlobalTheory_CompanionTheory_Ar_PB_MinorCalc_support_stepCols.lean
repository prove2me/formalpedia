-- Prove2me | Theorems.hex_08.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_stepCols
-- name    : GlobalTheory.CompanionTheory.Ar.PB.MinorCalc.support_stepCols
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:43.657367+00:00
-- url     : https://prove2.me/theorems/08fb75bf-a55a-5e14-9ea4-4ab27b22b6b4
-- title:
--   Minor Calc: support step Cols
-- statement:
--   The Minor Calc construction uses the support step Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockDiagonalMinorVanishing.lean#L120-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockDiagonalMinorVanishing.lean#L120-L133

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.MinorCalc.support_stepCols {N j : ℕ} {i : Fin N} (hj : j ≤ N) (bb : Matrix (Fin N) (Fin N) R)
    (hd : IsBlockDiag j bb) (ht : bb.BlockTriangular id) (k c : Fin N) (hc : c ∈ stepCols N j i)
    (hk : k ∉ stepCols N j i) : bb k c = 0 := by sorry
