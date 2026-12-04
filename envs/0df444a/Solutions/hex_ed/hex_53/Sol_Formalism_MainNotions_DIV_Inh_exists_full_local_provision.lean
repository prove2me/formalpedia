-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.exists_full_local_provision
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:10:42.17366+00:00
-- url     : https://prove2.me/submissions/f0a67557-0f8b-42c9-8414-09c97e2dab23

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Theorems.hex_50.hex_d6.Thm_Formalism_MainNotions_DIV_Inh_nonempty_coefficient_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open LocalProvisionModel
variable (D : D7)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution :
    ∃ P : ModuliIntegralCharts.Prov D, ∀ r j, 1 ≤ j → j + 1 ≤ r → ∃ w : P.Dat, P.rk w = r ∧ P.jj w = j := by
  refine ⟨provDegenerate D {rj : ℕ × ℕ // 1 ≤ rj.2 ∧ rj.2 + 1 ≤ rj.1} (fun w => w.1.1) (fun w => w.1.2)
    (fun w => w.2) (fun _ p => mpTrivialAb D p (Classical.choice (nonempty_coefficient_field p))), ?_⟩
  intro r j hj hr
  exact ⟨⟨(r, j), hj, hr⟩, rfl, rfl⟩
end Formalism.MainNotions.DIV.Inh
