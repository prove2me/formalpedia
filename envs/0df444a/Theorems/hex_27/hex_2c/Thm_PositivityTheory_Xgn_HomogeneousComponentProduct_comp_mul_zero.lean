-- Prove2me | Theorems.hex_27.hex_2c.Thm_PositivityTheory_Xgn_HomogeneousComponentProduct_comp_mul_zero
-- name    : PositivityTheory.Xgn.HomogeneousComponentProduct.comp_mul_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:33.252992+00:00
-- url     : https://prove2.me/theorems/272c0e38-a804-5c13-b6df-f5fa9ccf9cf8
-- title:
--   Homogeneous Component Product: comp mul zero
-- statement:
--   The Homogeneous Component Product construction uses the comp mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HomogeneousPairComponent.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HomogeneousPairComponent.lean#L27-L33

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_e0.hex_ae.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HomogeneousPairComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HomogeneousComponentProduct

theorem PositivityTheory.Xgn.HomogeneousComponentProduct.comp_mul_zero {σ M R : Type*} [CommRing R] [AddCommMonoid M] (w : σ → M)
    (g : MvPolynomial σ R) (bg : M) (hg : IsWeightedHomogeneous w g bg) (c : M)
    (hc : ∀ b, c ≠ b + bg) (s : MvPolynomial σ R) :
    weightedHomogeneousComponent w c (s * g) = 0 := by sorry
