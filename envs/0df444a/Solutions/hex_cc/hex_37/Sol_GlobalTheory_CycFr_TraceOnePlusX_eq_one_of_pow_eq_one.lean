-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.eq_one_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:06.441843+00:00
-- url     : https://prove2.me/submissions/224557c2-05d4-432f-b724-4678b4074639

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_c9.hex_63.Thm_GlobalTheory_CycFr_TraceOnePlusX_dvd_iff_toZMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycFr.TraceOnePlusX
theorem _root_.solution (hl : l ≠ 2) (x : ℤ_[l]) (n : ℕ) (hn : n ≠ 0) (hx : x ^ n = 1)
    (h1 : PadicInt.toZMod x = 1) : x = 1 := by
  have hp : l.Prime := Fact.out
  have hP : Prime (l : ℤ_[l]) := PadicInt.prime_p
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hp.ne_one
  have hd : (l : ℤ_[l]) ∣ x - 1 := by rw [dvd_iff_toZMod, map_sub, h1]; simp
  have hnd : ¬ (l : ℤ_[l]) ∣ x := by rw [dvd_iff_toZMod, h1]; simp
  have e1 := emultiplicity_pow_prime_pow_sub_pow_prime_pow hP (hp.odd_of_ne_two hl) hd hnd k
  have hd2 : (l : ℤ_[l]) ∣ x ^ l ^ k - 1 := by rw [dvd_iff_toZMod, map_sub, map_pow, h1]; simp
  have hnd2 : ¬ (l : ℤ_[l]) ∣ x ^ l ^ k := by rw [dvd_iff_toZMod, map_pow, h1]; simp
  have hm2 : ¬ (l : ℤ_[l]) ∣ (m : ℤ_[l]) := by
    rw [dvd_iff_toZMod, map_natCast, ZMod.natCast_eq_zero_iff]; exact hm
  have e2 := emultiplicity_pow_sub_pow_of_prime hP hd2 hnd2 hm2
  rw [← pow_mul, hx, one_pow, sub_self, emultiplicity_zero] at e2
  rw [one_pow, ← e2] at e1
  by_contra hne
  have hf : FiniteMultiplicity (l : ℤ_[l]) (x - 1) :=
    FiniteMultiplicity.of_prime_left hP (sub_ne_zero.2 hne)
  rw [hf.emultiplicity_eq_multiplicity] at e1
  exact absurd e1.symm (by exact_mod_cast ENat.coe_ne_top _)
end GlobalTheory.CycFr.TraceOnePlusX
