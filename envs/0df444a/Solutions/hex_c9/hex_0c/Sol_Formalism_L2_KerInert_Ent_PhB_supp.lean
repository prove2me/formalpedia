-- Prove2me | solution 1 for Formalism.L2.KerInert.Ent.PhB_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:25.171835+00:00
-- url     : https://prove2.me/submissions/106e8653-79b0-44a6-9a41-3049e0dee150

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
import Theorems.hex_a5.hex_49.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_X_mem
import Theorems.hex_2c.hex_7f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_subst_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p))
namespace Formalism.L2.KerInert.Ent
theorem _root_.solution (j : ℕ) (v : X.Pl) : PhB X be j v ∈ Gen.SuppOn (en_pi X j) v := by
  unfold PhB
  refine Subring.sum_mem _ fun e _ => ?_
  unfold sub2
  refine Gen.subst_mem (π := fun _ : Fin 2 => v) MvPowerSeries.HasSubst.X_X (fun _ _ _ _ => rfl) fun s _ => ?_
  fin_cases s
  · exact Gen.X_mem rfl
  · exact Gen.X_mem rfl
end Formalism.L2.KerInert.Ent
