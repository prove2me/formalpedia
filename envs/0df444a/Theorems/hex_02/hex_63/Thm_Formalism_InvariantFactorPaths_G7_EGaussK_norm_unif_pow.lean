-- Prove2me | Theorems.hex_02.hex_63.Thm_Formalism_InvariantFactorPaths_G7_EGaussK_norm_unif_pow
-- name    : Formalism.InvariantFactorPaths.G7.EGaussK.norm_unif_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:09:34.67247+00:00
-- url     : https://prove2.me/theorems/026394f1-c51e-57c3-851b-45b5ec222d94
-- title:
--   EGauss K: norm unif pow
-- statement:
--   The EGauss K construction uses the norm unif pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean#L103-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean#L103-L130

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_b5.hex_e8.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementGK
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Theorems.hex_e4.hex_de.Thm_Formalism_InvariantFactorPaths_G7_DeterminantJetScaling_norm_unif_pow
import Theorems.hex_bc.hex_bd.Thm_Formalism_InvariantFactorPaths_G7_norm_unif_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp frameJet jetPair minorProd)
open Formalism.GrowthSums (gamP rhoP gainG excessGain)
open Formalism.InvariantFactorPaths.G7.EGaussK
open EGauss

theorem Formalism.InvariantFactorPaths.G7.EGaussK.norm_unif_pow {K : Type} [NormedField K] {p : ℕ} [hp : Fact p.Prime]
    (hn : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p ^ 2 - 1) = (p : K))
    (d : ℕ) : ‖ϖ ^ d‖ = (p : ℝ) ^ (-(rhoP p * d)) := by sorry
