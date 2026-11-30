-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.elem_conj_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:19.138787+00:00
-- url     : https://prove2.me/submissions/0dafc811-f816-4eba-ad9a-04eef8d588d8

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
theorem _root_.solution (k : Fin N) (w : Fin N → ℂ) (B : Matrix (Fin N) (Fin N) ℂ)
    (i m : Fin N) : ((elem k w)ᴴ * B) i m = B i m + star (w i) * B k m := by
  simp only [Matrix.mul_apply, conjTranspose_apply, elem, Matrix.of_apply, star_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
