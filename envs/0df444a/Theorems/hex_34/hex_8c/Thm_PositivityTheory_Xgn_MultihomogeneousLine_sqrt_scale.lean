-- Prove2me | Theorems.hex_34.hex_8c.Thm_PositivityTheory_Xgn_MultihomogeneousLine_sqrt_scale
-- name    : PositivityTheory.Xgn.MultihomogeneousLine.sqrt_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:57:43.937406+00:00
-- url     : https://prove2.me/theorems/348ca2b3-394d-5f11-9c13-fc8a0818568e
-- title:
--   Multihomogeneous Line: sqrt scale
-- statement:
--   The Multihomogeneous Line construction uses the sqrt scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousLineBundle.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousLineBundle.lean#L30-L32

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_46.hex_83.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PolynomialEvalComplexConjugate
import Definitions.hex_a8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MultihomogeneousEvalScale
import Definitions.hex_c8.hex_0c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PolynomialNormSquareSmooth
import Definitions.hex_b1.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MultihomogeneousLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MultihomogeneousLine

theorem PositivityTheory.Xgn.MultihomogeneousLine.sqrt_scale (x y N D : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt ((x ^ 2 * N) / (y ^ 2 * D)) = x / y * Real.sqrt (N / D) := by sorry
