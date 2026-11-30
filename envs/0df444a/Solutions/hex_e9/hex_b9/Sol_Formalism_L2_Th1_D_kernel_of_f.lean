-- Prove2me | solution 1 for Formalism.L2.Th1.D.kernel_of_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:48:01.893087+00:00
-- url     : https://prove2.me/submissions/96f5a9f6-3db4-4100-a4f3-c03338e5bdbd

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
import Theorems.hex_15.hex_6e.Thm_Formalism_L2_Th1_D_omega_integral_criterion
import Theorems.hex_2d.hex_d7.Thm_Formalism_L2_Th1_D_theta_integer_is_theta_log
import Theorems.hex_8e.hex_44.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_logRescale
import Theorems.hex_ff.hex_ca.Thm_Formalism_InvariantFactorPaths_G7_Top_kernel_from_k_one_k
import Theorems.hex_9b.hex_83.Thm_Formalism_InvariantFactorPaths_G7_Top_logRescale
import Theorems.hex_61.hex_9c.Thm_Formalism_L2_Th1_D_betaHypOfF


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp Unram entLog oneLog thetaZ thetaOne frameJet frameJetOne
  nablaO)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp OmOK lamF thetaLog sSub zLin)
namespace Formalism.L2.Th1.D
theorem _root_.solution : KernelOfF := by
  intro p _ K0 _ _ _ _ σ hU hζ F hF be hF1 hF2 K _ _ _ j ν r0 r1 _ hj hϖ om oms hO hT U0 Φ hU0 hΦ0
    hΦ TT colN hts hp I n
  obtain ⟨ϖ, hϖ⟩ := hϖ
  have hnp : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast j, hj]
    exact hU.2.2.1
  have hpK : (p : K) ≠ 0 := by exact_mod_cast hU.1.ne_zero
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    apply hpK
    rw [← hϖ, zero_pow]
    have : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hU.2.1.le 2
    omega
  obtain ⟨-, -, μ, hμ0, -, hμ, -, -⟩ := Formalism.InvariantFactorPaths.G7.Top.logRescale K p ϖ hU.1 hnp hϖ
  rw [theta_integer_is_theta_log K0 K p ν r0 r1 σ j om oms ϖ μ hU.1.two_le hϖ0 hμ0 hμ]
  exact Formalism.InvariantFactorPaths.G7.Top.kernel_from_k_one_k p K0 σ hU hζ F hF be (betaHypOfF K0 p σ hU F be hF1 hF2) K j
    ν r0 r1 hj _ _ ϖ μ U0 Φ hϖ (omega_integral_criterion K0 K p ν σ j hU hj om oms hO hT) hμ0 hμ hU0 hΦ0 hΦ
    TT colN hts hp I n
end Formalism.L2.Th1.D
