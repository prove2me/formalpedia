-- Prove2me | solution 1 for ssc_ham_stream_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:39:23.569828+00:00
-- url     : https://prove2.me/submissions/bbf872b1-ab51-49e1-9e0b-e004a9c8db6f

import Definitions.hex_10.hex_97.Def_SscHamStream
import Theorems.hex_bb.hex_ef.Thm_ssc_ham_streamed_membership
import Theorems.hex_7f.hex_4c.Thm_ssc_ham_empty_representative
import Theorems.hex_49.hex_b5.Thm_ssc_ham_boundary_downward
import Theorems.hex_84.hex_b5.Thm_ssc_ham_small_partial_matchings
import Theorems.hex_55.hex_2a.Thm_ssc_ham_choose_bound

open Ssc Ssc.HamCuts Ssc.HamStream
theorem solution {n m : ℕ} (src dst : Fin m→Fin n) (root : Fin n) (G : Finset (Fin m)) :
    let F := family src dst G
    Downward F ∧ (∅:Finset (Fin m))∈F ∧
      (∀S : Finset (Fin m),S∈F ↔ BoundaryMinimum src dst root G S) ∧
      (small F (ell n)).card<(d n m)^(ell n) := by
  intro F
  have mem (S : Finset (Fin m)) : S∈F ↔ BoundaryMinimum src dst root G S := by
    simpa only [F,family,Finset.mem_filter,Finset.mem_univ,true_and] using ssc_ham_streamed_membership src dst root G S
  refine ⟨fun S hS T sub=>(mem T).2 (ssc_ham_boundary_downward src dst root ((mem S).1 hS) sub),
    (mem _).2 (ssc_ham_empty_representative src dst root G),mem,?_⟩
  let e := ell n
  let r := radix n
  have ep : 0<e := ellPos n
  by_cases h : 2≤n
  · have half := ellSmall h
    have cut := ssc_ham_small_partial_matchings src dst root G ep half (small F e) (fun S h=>(mem S).1 (Finset.mem_filter.mp h).1)
      (fun S h=>(Finset.mem_filter.mp h).2)
    have eR : 0<(e:ℝ) := by exact_mod_cast ep
    have bound := ssc_ham_choose_bound n e ep (by change ell n≤n/2 at half;change ell n≤n;omega)
    let a : ℝ := Real.exp 1*n/e
    have a0 : 0≤a := by dsimp [a];positivity
    have cap : 6*n<e*r := Nat.lt_mul_div_succ _ ep
    have room : 6*(n:ℝ)<(e:ℝ)*r := by exact_mod_cast cap
    have lim : 2*a≤(r:ℝ) := by
      change 2*(Real.exp 1*n/e)≤_
      rw [←mul_div_assoc]
      apply (div_le_iff₀ eR).2
      nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Nat.cast_nonneg n)]
    have rr : 4*a^2≤(r:ℝ)^2 := by nlinarith [pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤2) a0) lim 2]
    have cuts : (((small F e).card:ℕ):ℝ)<((r:ℝ)^2)^e := calc
      _ < ((n.choose e:ℕ):ℝ)^2*4^e := by exact_mod_cast cut
      _ ≤ (a^e)^2*4^e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) bound _) (by positivity)
      _ = (4*a^2)^e := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm e 2,mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) rr e
    rw [d,if_pos h]
    exact_mod_cast cuts
  · let all_ := (Finset.univ : Family m)
    have massAll : all_.card=2^m := by simp [all_]
    have sub : (small F e).card≤all_.card := Finset.card_le_univ _
    rw [massAll] at sub
    rw [d,if_neg h]
    exact (Nat.lt_succ_of_le sub).trans_le (Nat.le_self_pow (by omega : e≠0) _)
