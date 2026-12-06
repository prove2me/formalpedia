-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_pow_dvd_of_bdRPlus_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:07:16.862461+00:00
-- url     : https://prove2.me/submissions/d46f370c-0024-4557-8340-2c91c06c70a7

import Mathlib
import Definitions.hex_07.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowDvdOfBdRPlusDvd
import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowDvdOfBdRPlusDvdStatement
import Theorems.hex_24.hex_65.Thm_GlobalTheory_BSP_DivTransfer_div_transfer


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), aDp l (bk.ev bk.E) ≠ 0 ∧ ∀ (m : ℕ) (s : bk.S), aDp l (bk.ev bk.E) ^ m ∣ aDp l (bk.ev s) → bk.E ^ m ∣ s := by
  first | exact @GlobalTheory.BSP.DivTransfer.div_transfer | exact GlobalTheory.BSP.DivTransfer.div_transfer | (intros; apply GlobalTheory.BSP.DivTransfer.div_transfer <;> assumption)
end _root_.GlobalTheory.T
