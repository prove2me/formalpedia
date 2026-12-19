-- Prove2me | Theorems.hex_43.hex_a4.Thm_GlobalTheory_HilbertThetaSeries_CuspOne_weightSlash_hilbertAffine_apply
-- name    : GlobalTheory.HilbertThetaSeries.CuspOne.weightSlash_hilbertAffine_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T23:05:52.721747+00:00
-- url     : https://prove2.me/theorems/43a4f3c7-6434-5265-bb05-7e5961eac4a4
-- title:
--   Cusp One: weight Slash hilbert Affine apply
-- statement:
--   The Cusp One construction uses the weight Slash hilbert Affine apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/SystemCuspInfinityComponentCongrOne.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/SystemCuspInfinityComponentCongrOne.lean#L52-L55

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_45.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SlashAddSmulPow
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Definitions.hex_b0.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsDifferentGeneratorTotallyPositiveTranslate
import Definitions.hex_20.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsInGScalarMulAndAbsNormDetMulAbsFEq
import Definitions.hex_ad.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HasQExpansionAffineTranslateCoeff
import Definitions.hex_4e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertQExpPadicBoundAlgebraProperties
import Definitions.hex_7a.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_FinSupp
import Definitions.hex_30.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SystemCuspInfinityComponentCongrOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_36.hex_8e.Thm_GlobalTheory_HilbertThetaSeries_QAff_weightSlash_hilbertAffine_apply
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.CuspOne

theorem GlobalTheory.HilbertThetaSeries.CuspOne.weightSlash_hilbertAffine_apply {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (ξ : Fˣ) (g : Hn F → ℂ) :
    sl0 k (toInf (aff ξ 0)) g = fun z => g (act (toInf (aff ξ 0)) z) := by sorry
