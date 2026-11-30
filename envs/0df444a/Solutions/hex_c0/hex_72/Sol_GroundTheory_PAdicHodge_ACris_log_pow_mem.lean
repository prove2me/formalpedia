-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.log_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:06:20.798021+00:00
-- url     : https://prove2.me/submissions/fb1326eb-aae7-42f0-8951-de51d66acc0a

import Mathlib
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e6.hex_06.Thm_GroundTheory_PAdicHodge_IsAdicSum_mul_left
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_28.hex_c9.Thm_GroundTheory_PAdicHodge_isAdicSum_of_eq_zero
import Theorems.hex_95.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_p_mem
import Theorems.hex_07.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_log_eq_of_isAdicSum
import Theorems.hex_d1.hex_d9.Thm_GroundTheory_PAdicHodge_ACris_logTermZero_eq_mul_of_lt
import Theorems.hex_2e.hex_49.Thm_GroundTheory_PAdicHodge_ACris_logTermZero_pred_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
set_option maxHeartbeats 2000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ RingHom.ker θ) {c : ACrisZero K p}
    (hc : (algebraMap (AInf K p) (ACrisZero K p) x) ^ (p - 1) = (p : ACrisZero K p) * c) :
    log hx ^ (p - 1) ∈ 𝔭 := by
  have hsmall : ∀ n, ∃ w : ACrisZero K p, n < p →
      logTermZero hx n = algebraMap (AInf K p) (ACrisZero K p) x * w := fun n => by
    by_cases hn' : n + 1 < p
    · obtain ⟨w, hw⟩ := logTermZero_eq_mul_of_lt hx hn'
      exact ⟨w, fun _ => hw⟩
    · by_cases hn : n < p
      · have hnp : n = p - 1 := by omega
        subst hnp
        exact ⟨_, fun _ => logTermZero_pred_eq hx hc⟩
      · exact ⟨0, fun h => absurd h hn⟩
  choose w hw using hsmall
  let b0 : ℕ → ACrisZero K p := fun n => if n < p then 0 else
    (-1) ^ n * ((n.factorial / p : ℕ) : ACrisZero K p) * dpowZero hx (n + 1)
  have hbmem : ∀ k n, p * (k + 1) ≤ n →
      algebraMap (ACrisZero K p) (ACris K p) (b0 n) ∈ 𝔭 ^ k := fun k n hn => by
    have hnp : ¬ n < p := by nlinarith [hp.out.one_lt]
    refine algebraMap_mem_pow ?_
    simp only [b0, hnp, if_false]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (natCast_mem_pow ?_))
    obtain ⟨d, hd⟩ := pow_dvd_factorial (p := p) hn
    rw [hd, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.out.pos]
    exact Dvd.intro d rfl
  obtain ⟨s, hs⟩ := exists_isAdicSum (I := 𝔭)
    (a := fun n => algebraMap (ACrisZero K p) (ACris K p) (b0 n)) fun k => ⟨p * (k + 1), hbmem k⟩
  let a0 : ℕ → ACrisZero K p := fun n => if n < p then logTermZero hx n else 0
  have hsplit : ∀ n, a0 n + (p : ACrisZero K p) * b0 n = logTermZero hx n := fun n => by
    by_cases hn : n < p
    · simp [a0, b0, hn]
    · simp only [a0, b0, hn, if_false, zero_add, logTermZero]
      have hdvd : p ∣ n.factorial := Nat.dvd_factorial hp.out.pos (not_lt.1 hn)
      conv_rhs => rw [← Nat.mul_div_cancel' hdvd, Nat.cast_mul]
      ring
  have hsplit' : ∀ n, algebraMap (ACrisZero K p) (ACris K p) (a0 n) +
      algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p) *
        algebraMap (ACrisZero K p) (ACris K p) (b0 n) = logTerm hx n := fun n => by
    rw [logTerm, ← hsplit n, map_add, map_mul]
  have ha'sum : IsAdicSum 𝔭 (fun n => algebraMap (ACrisZero K p) (ACris K p) (a0 n))
      (∑ n ∈ Finset.range p, algebraMap (ACrisZero K p) (ACris K p) (a0 n)) :=
    isAdicSum_of_eq_zero fun n hn => by simp [a0, not_lt.2 hn]
  have ht : log hx = ∑ n ∈ Finset.range p, algebraMap (ACrisZero K p) (ACris K p) (a0 n) +
      algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p) * s :=
    log_eq_of_isAdicSum ((ha'sum.add (hs.mul_left _)).congr hsplit')
  have hfin : ∑ n ∈ Finset.range p, algebraMap (ACrisZero K p) (ACris K p) (a0 n) =
      algebraMap (ACrisZero K p) (ACris K p) (algebraMap (AInf K p) (ACrisZero K p) x) *
        ∑ n ∈ Finset.range p, algebraMap (ACrisZero K p) (ACris K p) (w n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    simp only [a0, hn', if_true]
    rw [hw n hn', map_mul]
  have hp0 : Ideal.Quotient.mk 𝔭 (algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 algebraMap_p_mem
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ht, hfin, map_add, map_mul (Ideal.Quotient.mk 𝔭)
    (algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p)), hp0, zero_mul, add_zero, map_mul,
    mul_pow, ← map_pow, ← map_pow, hc, map_mul, map_mul, hp0, zero_mul, zero_mul]
end GroundTheory.PAdicHodge.ACris
