-- Prove2me | Theorems.hex_16.hex_26.Thm_GlobalTheory_ThetaZeroAlg_host_imagQuadratic_discriminant_mod_four
-- name    : GlobalTheory.ThetaZeroAlg.host_imagQuadratic_discriminant_mod_four
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:46:04.444512+00:00
-- url     : https://prove2.me/theorems/1626fff5-1e7b-5223-8115-4bfd17e0aa38
-- title:
--   Theta Zero Alg: host imag Quadratic discriminant mod four
-- statement:
--   The Theta Zero Alg construction uses the host imag Quadratic discriminant mod four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvenThetaIteratedDerivZeroAlgebraic.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvenThetaIteratedDerivZeroAlgebraic.lean#L40-L40

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_ad.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_TorsValsFinite
import Definitions.hex_c2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JInvNormLeOne
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
import Definitions.hex_cb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaZeroAlg
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory.IsogConst
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem GlobalTheory.ThetaZeroAlg.host_imagQuadratic_discriminant_mod_four (D : D7) : D.host.d % 4 = 3 := by sorry
