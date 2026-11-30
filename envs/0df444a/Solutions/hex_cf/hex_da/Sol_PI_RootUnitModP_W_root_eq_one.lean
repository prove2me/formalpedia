-- Prove2me | solution 1 for PI.RootUnitModP.W.root_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:12.657993+00:00
-- url     : https://prove2.me/submissions/881a00ce-73d3-483d-9594-2ae6ea5dd606

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain
import Theorems.hex_97.hex_8e.Thm_PI_RootUnitModP_W_pow_sub_one_mem
import Theorems.hex_e3.hex_79.Thm_PI_RootUnitModP_W_order_mem_pow
import Theorems.hex_ab.hex_84.Thm_PI_RootUnitModP_W_prime_eq_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.RootUnitModP PI.RootUnitModP.W
open NumberField IsDedekindDomain
namespace PI.RootUnitModP.W
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) (hPp : P.IsPrime)
    (g : ℕ) (hg : g.Prime) (hg3 : 3 ≤ g) (hgP : (g : R) ∈ P) (hgP2 : (g : R) ∉ P ^ 2)
    (ζ : R) (n : ℕ) (hn : 0 < n) (hζn : ζ ^ n = 1) (hζP : ζ - 1 ∈ P) : ζ = 1 := by
  by_contra hne
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hζn⟩
  have hm0 : 0 < orderOf ζ := hfin.orderOf_pos
  have hm1 : orderOf ζ ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
  have hdvd : orderOf ζ / q ∣ orderOf ζ := Nat.div_dvd_of_dvd hqm
  have hne0 : orderOf ζ / q ≠ 0 := by
    intro h
    rcases Nat.div_eq_zero_iff.1 h with h' | h'
    · exact hq.ne_zero h'
    · exact absurd (Nat.le_of_dvd hm0 hqm) (not_le.2 h')
  have hη0 := (IsPrimitiveRoot.orderOf ζ).pow_of_dvd hne0 hdvd
  rw [Nat.div_div_self hqm hm0.ne'] at hη0
  have hηP : ζ ^ (orderOf ζ / q) - 1 ∈ P := pow_sub_one_mem P hζP _
  have hqmem := order_mem_pow P hq.one_le hη0 hηP
  have hqP : (q : R) ∈ P := Ideal.pow_le_self (by have := hq.two_le; omega) hqmem
  have hqg : q = g := prime_eq_of_mem P hPp.ne_top hq hg hqP hgP
  subst hqg
  exact hgP2 (Ideal.pow_le_pow_right (by omega) hqmem)
end PI.RootUnitModP.W
