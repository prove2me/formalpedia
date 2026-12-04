-- Prove2me | solution 1 for GlobalTheory.T.cyclotomicPowerSeriesData_lev_isExpansionAtZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:25.626592+00:00
-- url     : https://prove2.me/submissions/6a70c795-a20e-462b-8940-8577a50673c4

import Mathlib
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesDataLevIsExpansionAtZeta
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_a5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesDataLevIsExpansionAtZetaStatement
import Theorems.hex_70.hex_de.Thm_GlobalTheory_HWL_LevExp_lev_isExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l) (Γ : GamS P K s LL) (R : WSer Γ), ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → ∀ a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)), IsExp ζ (toLL a i) (R.lev i ζ a) := by
  first | exact @GlobalTheory.HWL.LevExp.lev_isExp | exact GlobalTheory.HWL.LevExp.lev_isExp | (intros; apply GlobalTheory.HWL.LevExp.lev_isExp <;> assumption)
end _root_.GlobalTheory.T
