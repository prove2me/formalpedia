-- Prove2me | solution 1 for Formalism.L2.KerInert.Sigma.lamC_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:28:41.576593+00:00
-- url     : https://prove2.me/submissions/597c4c58-c036-4526-b637-042faf70fdca

import Mathlib
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_7b.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjTheta0
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_51.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_HomotheticLatticeIntegralOf
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_87.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PadicNormTwoHundredSixteenEqOneOfFiveLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Sigma
open NumberField Formalism.BasicNotions
namespace Formalism.L2.KerInert.Sigma
theorem _root_.solution {p : ℕ} [Fact p.Prime] (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]) (a : Formalism.MainNotions.TaylorLogMetric.Qbar) :
    Formalism.MainNotions.TaylorLogMetric.lamC lam (a : ℂ) = lam a := by
  unfold Formalism.MainNotions.TaylorLogMetric.lamC
  rw [dif_pos a.2]
end Formalism.L2.KerInert.Sigma
