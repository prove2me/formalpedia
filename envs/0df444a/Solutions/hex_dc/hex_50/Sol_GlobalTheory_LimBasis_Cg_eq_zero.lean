-- Prove2me | solution 1 for GlobalTheory.LimBasis.Cg.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:15:21.543576+00:00
-- url     : https://prove2.me/submissions/e394af7b-b83f-4a92-81aa-498d6d566414

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_0e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorization
import Definitions.hex_79.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LimitBreuilKisinBasisInvariantEtale
import Theorems.hex_4d.hex_f6.Thm_GlobalTheory_LimBasis_sep
import Theorems.hex_33.hex_52.Thm_GlobalTheory_LimBasis_Cg_dvd
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.LimBasis
variable {l : ℕ} [hl : Fact l.Prime]
variable {ι κ μ : Type} {n : ℕ}
namespace GlobalTheory.LimBasis
namespace Cg
theorem _root_.solution {M : Matrix ι κ (WCb l)} (h : ∀ n, Cg n M) : M = 0 := by
  refine Matrix.ext fun i j => ?_
  exact sep _ fun n => (h n).dvd i j
end Cg
end GlobalTheory.LimBasis
