-- Prove2me | solution 1 for GlobalTheory.BSP.DiscDvd.toDisc_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:55:38.474242+00:00
-- url     : https://prove2.me/submissions/14214c82-481a-4970-b14c-072efbd7b8c7

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_a1.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFree
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasis
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisin
import Definitions.hex_54.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPolyEqZeroOfDiscDvd
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Definitions.hex_b8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinClosedDiscNormMulMultiplicative
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDvdOfClosedDiscDvdEisensteinPow
import Theorems.hex_0e.hex_e0.Thm_P2M_GlobalTheory_BSP_DiscDvd____pos_lt_0652a1a42be2
import Theorems.hex_97.hex_71.Thm_GlobalTheory_BSP_toDisc_injective_of_topBasis
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete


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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscDvd
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BSP.DiscDvd
theorem _root_.solution (bk : BK K) : Function.Injective (toDisc l (X : bk.S) bk.ρ₀) := by
  haveI : IsAdicComplete bk.J bk.S := bk.complete
  exact (GlobalTheory.BSP.toDisc_injective_of_topBasis l K bk bk.S (RingHom.id bk.S) Unit (TopBasis.self bk.J) bk.ρ₀
    (ρ₀_pos_lt bk).1 (ρ₀_pos_lt bk).2).1
end GlobalTheory.BSP.DiscDvd
