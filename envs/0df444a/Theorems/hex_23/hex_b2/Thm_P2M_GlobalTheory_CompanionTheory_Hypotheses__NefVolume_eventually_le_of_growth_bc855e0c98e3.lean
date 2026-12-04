-- Prove2me | Theorems.hex_23.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_le_of_growth_bc855e0c98e3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_le_of_growth_bc855e0c98e3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:06:25.275178+00:00
-- url     : https://prove2.me/theorems/23b2236f-7a86-580c-9365-4f42afe19f2c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Nef Volume eventually le of growth bc855e0c98e3: P2 M Global Theory Companion Theory Hypotheses  Nef Volume eventually le of growth bc855e0c98e3
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Nef Volume eventually le of growth bc855e0c98e3 construction uses the P2 M Global Theory Companion Theory Hypotheses  Nef Volume eventually le of growth bc855e0c98e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoFinrankVeryAmple.lean#L145-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoFinrankVeryAmple.lean#L145-L165

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Definitions.hex_1b.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeLeSpanNorm
import Definitions.hex_7e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShift
import Definitions.hex_a2.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQShiftLe
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_6d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCoordNeZero
import Definitions.hex_b4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanGenericPointSectionInput
import Definitions.hex_ce.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanInputNefAmpleSectionCount
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_ed.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaKodOf
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_9b.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedSections
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneQuotientBound
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_23.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoFinrankVeryAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase VeryAmple MultipleVeryAmple IsNef baseDeg pullDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_le_of_growth_bc855e0c98e3 {D : ℕ} {f u : ℕ → ℝ} {X : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hu : Tendsto (fun n : ℕ => u n / (n : ℝ) ^ D) atTop (𝓝 X))
    (hle : ∀ᶠ τ : ℕ in atTop, f τ ≤ u (τ / p + 1)) :
    ∀ ε > 0, ∀ᶠ τ : ℕ in atTop, f τ / (τ : ℝ) ^ D ≤ X / (p : ℝ) ^ D + ε := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«NefVolume».«eventually_le_of_growth» := P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_le_of_growth_bc855e0c98e3
