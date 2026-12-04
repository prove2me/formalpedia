-- Prove2me | solution 1 for GlobalTheory.CoverTrace.norm_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:21.202434+00:00
-- url     : https://prove2.me/submissions/38d4d05b-8f23-4b61-a1b3-9a458449932e

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePowEqAlongLatticeTowerCover
import Theorems.hex_66.hex_ba.Thm_GlobalTheory_CoverTrace_norm_dot_le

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
open GlobalTheory GlobalTheory.CoverTrace
variable {E : Type} [NormedField E] [IsUltrametricDist E]
namespace GlobalTheory.CoverTrace
theorem _root_.solution {ι κ : Type} [Fintype κ] {A : Matrix ι κ E} {y : κ → E} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : ∀ i j, ‖A i j‖ ≤ α) (hy : ∀ j, ‖y j‖ ≤ β) (i : ι) :
    ‖(A *ᵥ y) i‖ ≤ α * β :=
  norm_dot_le hα hβ (fun j => hA i j) hy
end GlobalTheory.CoverTrace
