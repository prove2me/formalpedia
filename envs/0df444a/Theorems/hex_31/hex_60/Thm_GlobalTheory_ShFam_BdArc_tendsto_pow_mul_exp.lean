-- Prove2me | Theorems.hex_31.hex_60.Thm_GlobalTheory_ShFam_BdArc_tendsto_pow_mul_exp
-- name    : GlobalTheory.ShFam.BdArc.tendsto_pow_mul_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:30:36.226559+00:00
-- url     : https://prove2.me/theorems/31608d20-485e-50f7-8129-6a8d60c33c91
-- title:
--   Bd Arc: tendsto pow mul exp
-- statement:
--   The Bd Arc construction uses the tendsto pow mul exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TendstoPowMulExp.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TendstoPowMulExp.lean#L33-L44

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_77.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentRulBC
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_34.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteDimensionalOfLeHolSub
import Definitions.hex_f9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspPnormLeExpNegOfIsIsoStatement
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitLiftOfArcStatement
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitUnipotentOrderTwoStatement
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomainStatement
import Definitions.hex_31.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryArcLiftNotConvergesSymmetricDomainStatement
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameOrbitIsotropicVectorShortStatement
import Definitions.hex_70.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArcLiftPeriodsTendstoSpanStatement
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbitStatement
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnThetaPtNatural
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogBoundedNorm
import Definitions.hex_a1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeromorphicGermVanishesOfPeriodicExpModulusStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionInvariantFrameFunction
import Definitions.hex_c3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEquationHolomorphicLimitStatement
import Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlagStatement
import Definitions.hex_a6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramePointEigenframeStatement
import Definitions.hex_2f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpenStatement
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoPowMulExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.BdArc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.ShFam.BdArc.tendsto_pow_mul_exp (C C' c c' T : ℝ) (B : ℕ) (hc : 0 < c) (hc' : 0 < c') :
    Tendsto (fun w : ℂ => C * Real.exp (-c * (c' * (w.im - T))) * (C' * w.im ^ B)) imTop (𝓝 0) := by sorry
