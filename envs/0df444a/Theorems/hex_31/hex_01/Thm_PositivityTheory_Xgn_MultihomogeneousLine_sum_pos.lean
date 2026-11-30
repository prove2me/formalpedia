-- Prove2me | Theorems.hex_31.hex_01.Thm_PositivityTheory_Xgn_MultihomogeneousLine_sum_pos
-- name    : PositivityTheory.Xgn.MultihomogeneousLine.sum_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:57:47.896412+00:00
-- url     : https://prove2.me/theorems/3101d695-3dfc-551d-b13a-af917e9b2bb3
-- title:
--   Multihomogeneous Line: sum pos
-- statement:
--   The Multihomogeneous Line construction uses the sum pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousLineBundle.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousLineBundle.lean#L23-L28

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

theorem PositivityTheory.Xgn.MultihomogeneousLine.sum_pos {σ : Type} {n : ℕ} (u : Fin n → MvPolynomial σ ℤ) (z : σ → ℂ)
    (h : ∃ j, eval z (MvPolynomial.map (Int.castRingHom ℂ) (u j)) ≠ 0) :
    0 < ∑ j, ‖eval z (MvPolynomial.map (Int.castRingHom ℂ) (u j))‖ ^ 2 := by sorry
