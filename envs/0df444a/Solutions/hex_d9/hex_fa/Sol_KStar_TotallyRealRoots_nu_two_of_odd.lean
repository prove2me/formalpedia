-- Prove2me | solution 1 for KStar.TotallyRealRoots.nu_two_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:39.738654+00:00
-- url     : https://prove2.me/submissions/ce5ef38b-0fbf-4cae-a895-d6cc2ab841d2

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_e9.hex_70.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuBasic
import Theorems.hex_51.hex_9e.Thm_KStar_TotallyRealRoots_le_nu_iff
import Theorems.hex_83.hex_bc.Thm_KStar_nuStar_eq_nuStar_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
private theorem nb_red_eq_one {u : ℤ_[l]ˣ} : red l u = 1 ↔ (l : ℤ_[l]) ∣ (u : ℤ_[l]) - 1 := by
  rw [← Units.val_eq_one, show ((red l u : (ZMod l)ˣ) : ZMod l) = PadicInt.toZMod (u : ℤ_[l]) from rfl,
    ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
private theorem nb_two_dvd (u : ℤ_[2]ˣ) : ((2 : ℕ) : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 :=
  nb_red_eq_one.mp (Subsingleton.elim _ _)
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution (U : Subgroup ℤ_[2]ˣ) {tr : ℕ} (htr : Odd tr) :
    nu 2 U tr = nu 2 U 1 ∧ 1 ≤ nu 2 U tr := by
  constructor
  · refine nuStar_eq_nuStar_one PadicInt.prime_p ?_ ?_
    · rintro _ ⟨u, -, rfl⟩
      exact nb_two_dvd u
    · intro h
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff] at h
      exact (Nat.not_even_iff_odd.mpr htr) (even_iff_two_dvd.mpr h)
  · rw [← Nat.cast_one (R := ℕ∞), le_nu_iff]
    intro u _
    rw [pow_one, ← Units.val_pow_eq_pow_val]
    exact nb_two_dvd _
end KStar.TotallyRealRoots
