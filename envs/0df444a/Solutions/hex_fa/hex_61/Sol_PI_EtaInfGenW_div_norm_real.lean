-- Prove2me | solution 1 for PI.EtaInfGenW.div_norm_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:03:25.360047+00:00
-- url     : https://prove2.me/submissions/6d5e7c9c-db50-47bd-88ce-3ded67f9213e

import Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host
open PI PI.EtaInfGenW
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
namespace PI.EtaInfGenW
theorem _root_.solution (r : ℝ) (hr : r ≠ 0) :
    ((r : ℂ) / ((‖(r : ℂ)‖ : ℝ) : ℂ)) = if (r : ℂ).re < 0 then -1 else 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  split_ifs with h
  · rw [abs_of_neg h, Complex.ofReal_neg, div_neg, div_self (Complex.ofReal_ne_zero.mpr hr)]
  · rw [abs_of_nonneg (not_lt.mp h), div_self (Complex.ofReal_ne_zero.mpr hr)]
end PI.EtaInfGenW
