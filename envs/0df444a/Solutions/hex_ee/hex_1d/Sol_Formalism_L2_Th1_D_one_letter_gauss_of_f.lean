-- Prove2me | solution 1 for Formalism.L2.Th1.D.one_letter_gauss_of_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:48:04.87097+00:00
-- url     : https://prove2.me/submissions/54bc39f0-e0a8-48c8-a272-f3a4c47551cf

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
import Theorems.hex_fe.hex_28.Thm_Formalism_L2_Th1_D_unramified_top
import Theorems.hex_71.hex_1e.Thm_Formalism_DworkPowerSeriesWeights_admissibleTransfer
import Theorems.hex_df.hex_4a.Thm_Formalism_DworkPowerSeriesWeights_generalized_log_inverse
import Theorems.hex_58.hex_3c.Thm_Formalism_DworkPowerSeriesWeights_logarithm_weight_comparison
import Theorems.hex_f4.hex_78.Thm_Formalism_DworkPowerSeriesWeights_oneLetterGauss
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_69.hex_03.Thm_Formalism_L2_Th1_D_SingleLetterLog_owOK_two
import Theorems.hex_cd.hex_6e.Thm_Formalism_L2_Th1_D_biextension_hypotheses_of_level_one
import Theorems.hex_cb.hex_2b.Thm_Formalism_L2_Th1_D_single_letter_theta_factorization
import Theorems.hex_ae.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qf21_degLE_sum__6ee0aca4d412
import Theorems.hex_3e.hex_6a.Thm_P2M_UpperTheory_Reformulated_B_Qf22_biHom_sum__dada144c4504
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp Unram entLog oneLog thetaZ thetaOne frameJet frameJetOne
  nablaO)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp OmOK lamF thetaLog sSub zLin)
namespace Formalism.L2.Th1.D
theorem _root_.solution : OneLetterGaussOfF := by
  intro l _ K0 _ _ _ σ hU j hj F hF be0 hF1 hF2 hζ ph hph N0 N1 C U0 Φ hU0 hΦ0 hΦ p hp I a ha hsa n
  obtain ⟨ζ, hζ⟩ := hζ
  obtain ⟨U, hUi, hUeq⟩ := single_letter_theta_factorization K0 ℂ_[l] l N0 N1 σ j hU hj F hF be0 hF1 hF2 ζ hζ ph hph U0 Φ hU0
    hΦ0 hΦ
  obtain ⟨g, hg0, hg, -⟩ := Formalism.DworkPowerSeriesWeights.generalized_log_inverse.{0, 0} ℂ_[l] l hU.1
    (Fin N0 × Fin N1) id
  have hg' : ∀ y, MvPowerSeries.subst g (oneLog (K := ℂ_[l]) l y) = MvPowerSeries.X y := by
    intro y
    rw [(Formalism.DworkPowerSeriesWeights.logarithm_weight_comparison.{0} ℂ_[l] l 2 N0 N1).2.2 y]
    exact hg y
  obtain ⟨hT1, hT2, -, -⟩ := Formalism.DworkPowerSeriesWeights.admissibleTransfer K0 ℂ_[l] j hj l 2 N0 N1 ⊤ ζ
    (beMean (d := 2) l σ be0 (fun _ : Unit => (1 : K0)) (fun _ => 1) ζ)
  rw [hUeq g hg0 hg']
  exact Formalism.DworkPowerSeriesWeights.oneLetterGauss l N0 N1 C hU.2.1 _ (hT1 (unramified_top K0 l σ hU)) (j ζ)
    (hζ.map_of_injective j.injective) _
    (hT2 (biextension_hypotheses_of_level_one K0 l 2 σ hU le_rfl (by decide) F hF be0 hF1 Unit _ _ (SingleLetterLog.owOK_two σ) ζ hζ))
    1 (by simp) g hg0 hg' U hUi (-1) (Or.inr rfl) p hp I a ha hsa n
end Formalism.L2.Th1.D
