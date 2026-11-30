-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.sum_inv_mul_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:00.697712+00:00
-- url     : https://prove2.me/submissions/bbf33390-afd8-4110-aabc-015e47229e67

import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Fintype k]
    [Algebra (ZMod p) k] :
    ∑ x : k, x⁻¹ * algebraMap (ZMod p) k (Algebra.trace (ZMod p) k x) = -1 := by
  classical
  have hcard : Fintype.card k = p ^ Module.finrank (ZMod p) k := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := k), ZMod.card]
  have hn : 0 < Module.finrank (ZMod p) k := Module.finrank_pos
  simp_rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, Finset.mul_sum]
  rw [Finset.sum_comm]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hm, Finset.sum_range_succ']
  have h0 : ∑ x : k, x⁻¹ * x ^ p ^ 0 = -1 := by
    have h1 : ∀ x : k, x⁻¹ * x ^ p ^ 0 = 1 - if x = 0 then 1 else 0 := by
      intro x
      by_cases hx : x = 0 <;> simp [hx]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib]
    simp
  rw [h0, Finset.sum_eq_zero, zero_add]
  intro i hi
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpos : 1 < p ^ (i + 1) := Nat.one_lt_pow (by omega) hp1
  have h2 : ∀ x : k, x⁻¹ * x ^ p ^ (i + 1) = x ^ (p ^ (i + 1) - 1) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [inv_zero, zero_mul, zero_pow (by omega)]
    · rw [pow_sub₀ _ hx hpos.le, pow_one, mul_comm]
  simp_rw [h2]
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [hcard, hm, Nat.succ_eq_add_one]
  have h3 : p ^ (i + 1) < p ^ (m + 1) :=
    Nat.pow_lt_pow_right hp1 (by simpa using hi)
  omega
end DiscreteGroups.sglob.Stick
