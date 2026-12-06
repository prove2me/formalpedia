-- Prove2me | solution 1 for GlobalTheory.T.theta_ainf_period_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:49:13.980682+00:00
-- url     : https://prove2.me/submissions/4d63d065-58df-48f3-bec6-e39d2b20bc3b

import Mathlib
import Definitions.hex_6b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaAinfPeriodPowNeZero
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_99.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaAinfPeriodPowNeZeroStatement
import Theorems.hex_62.hex_f6.Thm_GlobalTheory_ThetaPer_thetaD_aDp_pow_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (n : ℕ), ((Per.θD l).comp (aDp l)) (τ ^ n) ≠ 0 := by
  first | exact @GlobalTheory.ThetaPer.thetaD_aDp_pow_ne_zero | exact GlobalTheory.ThetaPer.thetaD_aDp_pow_ne_zero | (intros; apply GlobalTheory.ThetaPer.thetaD_aDp_pow_ne_zero <;> assumption)
end _root_.GlobalTheory.T
