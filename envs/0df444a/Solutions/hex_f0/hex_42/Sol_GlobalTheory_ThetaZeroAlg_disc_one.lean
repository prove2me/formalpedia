-- Prove2me | solution 1 for GlobalTheory.ThetaZeroAlg.disc_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:47:11.557939+00:00
-- url     : https://prove2.me/submissions/ed2a63e9-36ef-4c9f-b6b0-2b1b30306b2a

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
import Theorems.hex_6e.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_discr_lamOf
import Theorems.hex_96.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g2_g3_eq_periodPair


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
namespace GlobalTheory.ThetaZeroAlg
theorem _root_.solution (B : Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    B.L.g₂ ^ 3 - 27 * B.L.g₃ ^ 2 = 1 := by
  have hL' : (B.L.lattice : Set ℂ) = TaylorLogMetric.lamOf D cc δ := by rw [← B.lat]; rfl
  obtain ⟨e2, e3⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g2_g3_eq_periodPair _ B.L hL'
  have h := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_discr_lamOf D cc hcc δ hδ
  rw [← e2, ← e3]
  exact h
end GlobalTheory.ThetaZeroAlg
