-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:33.808297+00:00
-- url     : https://prove2.me/submissions/8dedaca4-d7fe-4959-a4c3-379f868454da

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_f4.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_Hf_cont_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution (T : Tor D) {A B : VC D N N' → ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (crD T A B) := by
  have h1 := Hf_cont_diag T (N := N) (N' := N')
  unfold crD; fun_prop
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
