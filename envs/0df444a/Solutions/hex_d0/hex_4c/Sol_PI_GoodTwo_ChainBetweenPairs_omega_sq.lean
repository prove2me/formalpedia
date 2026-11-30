-- Prove2me | solution 1 for PI.GoodTwo.ChainBetweenPairs.omega_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:56.081802+00:00
-- url     : https://prove2.me/submissions/4713cd67-56e6-4c7a-88cf-e5e83621d843

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
import Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.GoodTwo PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)
namespace PI.GoodTwo.ChainBetweenPairs
theorem _root_.solution (d : ℕ) (hd : d % 4 = 3) :
    omegaK d ^ 2 = omegaK d - (((d + 1) / 4 : ℕ) : ℂ) := by
  have hdiv : (((d + 1) / 4 : ℕ) : ℂ) = ((d : ℂ) + 1) / 4 := by
    have h4 : 4 ∣ d + 1 := by omega
    rw [Nat.cast_div h4 (by norm_num)]
    push_cast
    ring
  have hs : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = d := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    push_cast
    rfl
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold omegaK
  rw [hdiv]
  linear_combination (((Real.sqrt d : ℝ) : ℂ) ^ 2 / 4) * hI - (1 / 4 : ℂ) * hs
end PI.GoodTwo.ChainBetweenPairs
