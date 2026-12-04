-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.inParam_sgn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:25:57.855529+00:00
-- url     : https://prove2.me/submissions/2391fb13-2742-4271-bf7f-cdd668dc6e9b

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_12.hex_b3.Thm_Formalism_L2_KerInert_K1_hasSubst_log
import Theorems.hex_ab.hex_f2.Thm_Formalism_L2_KerInert_K1_subst_single_var
import Theorems.hex_e5.hex_0a.Thm_Formalism_L2_KerInert_K1_hasSubst_sgn
import Theorems.hex_59.hex_2f.Thm_Formalism_L2_KerInert_K1_subst_log_sgn
import Theorems.hex_4a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_CoboundarySeries_subst_single_var
import Theorems.hex_6e.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_subst_single_var
import Theorems.hex_ab.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_subst_single_var
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_bb.hex_94.Thm_Formalism_L2_Th1_D_Pair_subst_single_var
import Theorems.hex_3d.hex_97.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_single_var
import Theorems.hex_96.hex_31.Thm_Formalism_L2_Th1_E_JetIntegrality_subst_single_var
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_15.hex_dd.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_subst_single_var


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.K1
theorem _root_.solution (hp : p ≠ 2) {σ τ : Type} [Finite σ] [Finite τ] (π : σ → τ) (ε : σ → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (d : MvPowerSeries σ (K0 p)) :
    inParam p (MvPowerSeries.subst (sgn (K0 p) π ε) d) = MvPowerSeries.subst (sgn (K0 p) π ε) (inParam p d) := by
  unfold inParam
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_sgn π ε) hasSubst_log,
    MvPowerSeries.subst_comp_subst_apply hasSubst_log (hasSubst_sgn π ε)]
  congr 1
  funext j
  rw [subst_single_var (hasSubst_sgn π ε), sgn, MvPowerSeries.subst_mul hasSubst_log, MvPowerSeries.subst_C,
    MvPowerSeries.subst_X hasSubst_log, subst_log_sgn hp _ _ (hε j)]
end Formalism.L2.KerInert.K1
