-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_local_data_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:27.239766+00:00
-- url     : https://prove2.me/submissions/32acec48-0978-4e8e-a3ea-f4f8edaaeb30

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Theorems.hex_a1.hex_0c.Thm_Formalism_MainNotions_DIV_Inh_nonempty_local_data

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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (nch : NChoice D)
    (h66 : ∀ (N : ℕ) (i : Fin 2), Nonempty (ModuliIntegralCharts.Loc D N N (D.host.g i))) :
    Nonempty (LiftErrorLocal.Loc D nch) ↔ CoreHyp D nch :=
  ⟨fun ⟨X⟩ => (⟨coreOfLoc X⟩ : Nonempty (Core D nch)), nonempty_local_data D nch h66⟩
end Formalism.MainNotions.DIV.Inh
