-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.Dl_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:49:25.913052+00:00
-- url     : https://prove2.me/submissions/d3494698-85e3-4780-9c1a-04e1dc69eba6

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Theorems.hex_dc.hex_47.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_zero
import Theorems.hex_24.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_Dl_cons
import Theorems.hex_a0.hex_95.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution (l : List (Matrix (Fin N') (Fin N) D.host.E)) : Dl lam l (0 : Ser) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Dl_cons, ih, der_zero]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
