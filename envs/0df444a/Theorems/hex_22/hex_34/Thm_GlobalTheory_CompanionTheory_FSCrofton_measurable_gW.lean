-- Prove2me | Theorems.hex_22.hex_34.Thm_GlobalTheory_CompanionTheory_FSCrofton_measurable_gW
-- name    : GlobalTheory.CompanionTheory.FSCrofton.measurable_gW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:09:32.937176+00:00
-- url     : https://prove2.me/theorems/2234514b-dd55-5c1a-9536-09bd1fd4dca1
-- title:
--   FSCrofton: measurable g W
-- statement:
--   The FSCrofton construction uses the measurable g W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralRandomSections.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralRandomSections.lean#L16-L18

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinCol
import Definitions.hex_29.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianWeightTotalMassStatement
import Definitions.hex_63.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaCompactDisjointRefinementStatement
import Definitions.hex_f3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalZeroCountStatement
import Definitions.hex_ac.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralRandomSections
import Theorems.hex_93.hex_3e.Thm_GlobalTheory_CompanionTheory_FSCrofton_LocalCrofton_measurable_gW
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.CompanionTheory.FSCrofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FSCrofton

theorem GlobalTheory.CompanionTheory.FSCrofton.measurable_gW (d : ℕ) (α : Type) [Fintype α] : Measurable (gW d α) := by sorry
