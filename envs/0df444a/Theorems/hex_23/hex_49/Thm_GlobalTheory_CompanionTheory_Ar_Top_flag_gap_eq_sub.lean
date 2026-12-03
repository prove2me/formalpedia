-- Prove2me | Theorems.hex_23.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Top_flag_gap_eq_sub
-- name    : GlobalTheory.CompanionTheory.Ar.Top.flag_gap_eq_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:46:30.414956+00:00
-- url     : https://prove2.me/theorems/2349d008-8456-5bdf-abf9-57fd470d7647
-- title:
--   Top: flag gap eq sub
-- statement:
--   The Top construction uses the flag gap eq sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightI9Properties.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightI9Properties.lean#L11-L14

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_da.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPolynomialEvalStatement
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_c1.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightI9Properties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.flag_gap_eq_sub {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (lam : Wt Ψ N) (τ : Ψ) (a : Fin N)
    (h : (a : ℕ) + 1 < N) :
    PB.gap (fun x : Ψ × Fin N => lam x.1 x.2) (τ, a) = lam τ a - lam τ ⟨(a : ℕ) + 1, h⟩ := by sorry
