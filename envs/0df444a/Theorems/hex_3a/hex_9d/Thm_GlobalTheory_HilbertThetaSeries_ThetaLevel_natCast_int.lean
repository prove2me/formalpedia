-- Prove2me | Theorems.hex_3a.hex_9d.Thm_GlobalTheory_HilbertThetaSeries_ThetaLevel_natCast_int
-- name    : GlobalTheory.HilbertThetaSeries.ThetaLevel.natCast_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:32:03.580736+00:00
-- url     : https://prove2.me/theorems/3a9d6e32-1702-5b39-b719-ca2f10b50545
-- title:
--   Theta Level: nat Cast int
-- statement:
--   The Theta Level construction uses the nat Cast int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ThetaSlashEighthRootOfSquareDet.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ThetaSlashEighthRootOfSquareDet.lean#L36-L37

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_45.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SlashAddSmulPow
import Definitions.hex_ef.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
import Definitions.hex_2f.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaSeriesTranslationTwistsCoefficients
import Definitions.hex_e5.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsFiniteRepsScaledLatticeCardNorm
import Definitions.hex_16.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertThetaSeriesPeriodicInversionFormula
import Definitions.hex_d8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_LatticeGaussSumTwistDualEqIndicator
import Definitions.hex_ae.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_LatticeNormalizedGaussSumEighthRoot
import Definitions.hex_40.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ThetaSlashEighthRootOfSquareDet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_82.hex_2e.Thm_MassDataMassesW_NLev_natCast_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.ThetaLevel
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.ThetaLevel.natCast_int (N : ℕ) : IsIntegral ℤ (N : F) := by sorry
