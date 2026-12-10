-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.norm_sq_prod_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:32.761202+00:00
-- url     : https://prove2.me/submissions/fcbd8c0f-4d0c-4454-bdeb-9fe42b6a5fff

import Definitions.hex_45.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllCancelInv
import Definitions.hex_64.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GramNDetNe
import Definitions.hex_a1.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_WeightLevelZeroEqOne
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution {ι : Type} [Fintype ι] (d : ι → ℂ) (k : ι → ℤ) :
    ‖∏ τ, d τ ^ k τ‖ ^ 2 = ∏ τ, ‖d τ‖ ^ (2 * k τ) := by
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [norm_zpow, ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  push_cast
  ring
end Formalism.L2.GlobalTheoryTheory.ColValS
