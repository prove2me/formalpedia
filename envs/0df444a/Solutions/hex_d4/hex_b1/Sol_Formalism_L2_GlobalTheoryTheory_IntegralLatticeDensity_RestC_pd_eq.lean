-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.pd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:01:44.372495+00:00
-- url     : https://prove2.me/submissions/d62a8696-fe4e-4853-8df8-c001c57335cc

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle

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
variable {σ : Type*} {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution (inst : DecidableEq σ) (k : σ) (F : MvPowerSeries σ ℂ_[p]) :
    @pd σ inst ℂ_[p] _ k F = MvPowerSeries.pderiv ℂ_[p] k F := by
  ext n
  rw [MvPowerSeries.coeff_pderiv, mul_comm]
  rfl
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
