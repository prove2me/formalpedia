-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.mul_elem_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:21:15.440842+00:00
-- url     : https://prove2.me/submissions/82e0baa4-5281-40a7-849c-9685b0ab6c89

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (k : Fin N) (w : Fin N → ℂ) (B : Matrix (Fin N) (Fin N) ℂ) (i m : Fin N) :
    (B * elem k w) i m = B i m + B i k * w m := by
  simp [Matrix.mul_apply, elem, mul_add, Finset.sum_add_distrib]
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
