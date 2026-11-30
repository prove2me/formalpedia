-- Prove2me | Theorems.hex_29.hex_c2.Thm_GlobalTheory_CompanionTheory_ChartSections_finrank_chartLatQ_shift_le
-- name    : GlobalTheory.CompanionTheory.ChartSections.finrank_chartLatQ_shift_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:19:27.818069+00:00
-- url     : https://prove2.me/theorems/29c2d6ca-d0ae-58f2-a718-3a92bbe98d95
-- title:
--   Chart Sections: finrank chart Lat Q shift le
-- statement:
--   The Chart Sections construction uses the finrank chart Lat Q shift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankChartLatQShiftLe.lean#L13-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankChartLatQShiftLe.lean#L13-L56

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_a2.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQShiftLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartSections

theorem GlobalTheory.CompanionTheory.ChartSections.finrank_chartLatQ_shift_le : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (b : K → ℤ) (e : K → ℕ) (M : ℕ), (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → (∀ k, e k ≤ M) →
    FiniteDimensional ℚ (chartLatQ y (b + fun _ => (M : ℤ)) 1) →
    Module.finrank ℚ (chartLatQ y (b + fun k => (e k : ℤ)) 1) ≤
      Module.finrank ℚ (chartLatQ y (b + fun _ => (M : ℤ)) 1) := by sorry
