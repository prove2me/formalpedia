-- Prove2me | solution 1 for CausalFailureRank.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T14:45:47.81751+00:00
-- url     : https://prove2.me/submissions/176a4845-9431-4311-879a-f373f445d978

import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Definitions.hex_8c.hex_15.Def_CausalFailureRank_G
import Definitions.hex_4e.hex_13.Def_CausalFailureRank_J
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.DominatedConvergence

section
open Set
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

def errSet (e : ℕ → Bool) (i : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => i ≤ j.val ∧ e j.val = true

theorem errSet_mem (e : ℕ → Bool) (i : ℕ) (j : Fin N) :
    j ∈ errSet (N:=N) e i ↔ i ≤ j.val ∧ e j.val = true := by simp [errSet]

theorem errSet_step (e : ℕ → Bool) (i : Fin N) :
    errSet e i.val = if e i.val then insert i (errSet e (i.val+1)) else errSet e (i.val+1) := by
  ext j
  by_cases h : e i.val = true
  · rw [if_pos h,Finset.mem_insert,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · have E : j = i := Fin.ext hj
      subst j
      simp [h]
    · have E : j ≠ i := fun E => hj (congrArg Fin.val E)
      have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      simp only [E,false_or,HH]
  · rw [if_neg h,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · simp [hj,h]
    · have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      rw [HH]

theorem errSet_card_step (e : ℕ → Bool) (i : Fin N) :
    (errSet (N:=N) e i.val).card = (errSet (N:=N) e (i.val+1)).card + if e i.val then 1 else 0 := by
  rw [errSet_step]
  split <;> rename_i H
  · rw [Finset.card_insert_of_notMem]
    simp [errSet_mem]
  · simp

theorem declPrefix_here (e : ℕ → Bool) (i : ℕ) : declPrefix e i i = [e i] := by
  simp [declPrefix,List.range_succ_eq_map]

theorem declPrefix_step (e : ℕ → Bool) (i j : ℕ) (h : i+1 ≤ j) :
    declPrefix e i j = e i :: declPrefix e (i+1) j := by
  have E : j-i+1 = (j-(i+1)+1)+1 := by omega
  rw [declPrefix,E,List.range_succ_eq_map,List.map_cons,List.map_map]
  unfold declPrefix
  simp only [Nat.add_zero]
  congr 1
  apply List.map_inj_left.mpr
  intro t _
  apply congrArg e
  omega

theorem change_bit_after {e : ℕ → Bool} (i : ℕ) (b : Bool) (j : ℕ) (h : i+1 ≤ j) :
    Function.update e i b j = e j := Function.update_of_ne (by omega) _ _

theorem current_bit (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    Function.update e i b i = b := Function.update_self i b e

theorem updated_suffix_err (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    errSet (N:=N) (Function.update e i b) (i+1) = errSet e (i+1) := by
  ext j
  simp only [errSet_mem]
  constructor <;> rintro ⟨H,E⟩ <;> exact ⟨H,by simpa only [change_bit_after i b _ H] using E⟩

theorem updated_suffix_prefix (e : ℕ → Bool) (i j : ℕ) (b : Bool) :
    declPrefix (Function.update e i b) (i+1) j = declPrefix e (i+1) j := by
  unfold declPrefix
  apply List.map_inj_left.mpr
  intro t _
  exact change_bit_after i b _ (by omega)

theorem handles_rec_mono (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)}
    (hr : R ⊆ R') {k k' : ℕ} (hk : k' ≤ k) :
    Handles S i R k → Handles S i R' k' := by
  rintro ⟨σ,H⟩
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  obtain ⟨r,h1,h2,h3,h4⟩ := H e (he.trans hk) j hj hj'
  exact ⟨r,h1,h2,hr h3,h4⟩

theorem handles_zero (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) :
    Handles S i R 0 := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  have h0 : (errSet (N:=N) e i).card = 0 := Nat.eq_zero_of_le_zero he
  have H := (Finset.card_eq_zero.mp h0)
  have ht := (errSet_mem e i j).mpr ⟨hj,hj'⟩
  rw [H] at ht
  simpa using ht

theorem handles_past (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ)
    (hi : N ≤ i) : Handles S i R k := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  omega

end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem changed_prefix_prepends (e : ℕ → Bool) (i j : ℕ) (b : Bool) (h : i+1 ≤ j) :
    declPrefix (Function.update e i b) i j = b :: declPrefix e (i+1) j := by
  rw [declPrefix_step _ _ _ h,updated_suffix_prefix,current_bit]

theorem one_error_now (i : Fin N) :
    (errSet (N:=N) (fun j => decide (j = i.val)) i.val).card = 1 := by
  have E : errSet (N:=N) (fun j => decide (j = i.val)) i.val = {i} := by
    ext j
    simp only [errSet_mem,decide_eq_true_eq,Finset.mem_singleton]
    constructor
    · exact fun h => Fin.ext h.2
    · rintro rfl
      simp
  rw [E,Finset.card_singleton]

theorem handles_step_skip (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R k → Handles S (i.val+1) R k := by
  rintro ⟨σ,H⟩
  refine ⟨fun ys => σ (false::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val false
  have Hf : (errSet (N:=N) f i.val).card ≤ k := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using he
  have F : f j.val = true := (change_bit_after i.val false j.val hj).trans hj'
  obtain ⟨r,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  refine ⟨r,?_,h2,h3,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (false :: declPrefix e (i.val+1) j.val) = some r
    rw [← changed_prefix_prepends e i.val j.val false hj]
    exact h1
  · change σ (false :: declPrefix e (i.val+1) j'.val) ≠ some r
    rw [← changed_prefix_prepends e i.val j'.val false hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val false j'.val hj1).trans hj3)

theorem handles_step_use (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) →
      ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k := by
  rintro ⟨σ,H⟩
  let now (j : ℕ) := decide (j = i.val)
  have hc : (errSet (N:=N) now i.val).card ≤ k+1 := by rw [one_error_now i]; omega
  obtain ⟨r,hr,hSi,hRi,_⟩ := H now hc i le_rfl (by simp [now])
  have hr' : σ [true] = some r := by simpa [declPrefix_here,now] using hr
  refine ⟨r,Finset.mem_inter.mpr ⟨hSi,hRi⟩,fun ys => σ (true::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val true
  have Hf : (errSet (N:=N) f i.val).card ≤ k+1 := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using Nat.add_le_add_right he 1
  have F : f j.val = true := (change_bit_after i.val true j.val hj).trans hj'
  obtain ⟨s,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  have HC : σ (declPrefix f i.val i.val) = some r := by
    simpa only [f,declPrefix_here,current_bit] using hr'
  have hb : s ≠ r := by
    intro ht
    exact h4 i le_rfl (by omega) (current_bit _ _ _) (HC.trans (congrArg some ht).symm)
  refine ⟨s,?_,h2,Finset.mem_erase.mpr ⟨hb,h3⟩,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (true :: declPrefix e (i.val+1) j.val) = some s
    rw [← changed_prefix_prepends e i.val j.val true hj]
    exact h1
  · change σ (true :: declPrefix e (i.val+1) j'.val) ≠ some s
    rw [← changed_prefix_prepends e i.val j'.val true hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val true j'.val hj1).trans hj3)

end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem declPrefix_ne_nil (e : ℕ → Bool) (i j : ℕ) : declPrefix e i j ≠ [] := by
  intro h
  have H := congrArg List.length h
  simpa [declPrefix] using H

def combineAllocator {q : ℕ} (a b : List Bool → Option (Fin q)) (r : Fin q) : List Bool → Option (Fin q)
  | [] => none
  | false::ys => a ys
  | true::ys => if ys = [] then some r else b ys

theorem handles_step_join (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ)
    (h0 : Handles S (i.val+1) R (k+1)) (h1 : ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k) :
    Handles S i.val R (k+1) := by
  obtain ⟨σ0,H0⟩ := h0
  obtain ⟨r,hr,σ1,H1⟩ := h1
  obtain ⟨hrS,hrR⟩ := Finset.mem_inter.mp hr
  let σ := combineAllocator σ0 σ1 r
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  have hec := errSet_card_step e i
  have HE : (errSet (N:=N) e i.val).card ≤ k+1 := he
  rw [hec] at HE
  cases h : e i.val
  · have hb : (errSet (N:=N) e (i.val+1)).card ≤ k+1 := by simpa [h] using HE
    have HJ : i.val+1 ≤ j.val := by
      by_contra hb
      have hh : j.val = i.val := by omega
      rw [hh,h] at hj'
      contradiction
    obtain ⟨s,a,b,c,d⟩ := H0 e hb j HJ hj'
    refine ⟨s,?_,b,c,fun j' hk1 hk2 hk3 => ?_⟩
    · rw [declPrefix_step _ _ _ HJ,h]
      exact a
    · have hJ' : i.val+1 ≤ j'.val := by
        by_contra hb
        have hh : j'.val = i.val := by omega
        rw [hh,h] at hk3
        contradiction
      rw [declPrefix_step _ _ _ hJ',h]
      exact d j' hJ' hk2 hk3
  · by_cases s : j.val = i.val
    · have sa : j = i := Fin.ext s
      subst j
      refine ⟨r,?_,hrS,hrR,fun j' hk1 hk2 _ => ?_⟩
      · rw [declPrefix_here,h]
        rfl
      · omega
    · have HJ : i.val+1 ≤ j.val := by omega
      have hb : (errSet (N:=N) e (i.val+1)).card ≤ k := by
        simp only [h,if_true] at HE
        omega
      obtain ⟨s,a,b,c,d⟩ := H1 e hb j HJ hj'
      obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp c
      refine ⟨s,?_,b,hMem,fun j' hk1 hk2 hk3 => ?_⟩
      · rw [declPrefix_step _ _ _ HJ,h]
        simpa [σ,combineAllocator,declPrefix_ne_nil] using a
      · by_cases t : j'.val = i.val
        · rw [t,declPrefix_here,h]
          simp [σ,combineAllocator,hNe.symm]
        · have HJ' : i.val+1 ≤ j'.val := by omega
          rw [declPrefix_step _ _ _ HJ',h]
          simpa [σ,combineAllocator,declPrefix_ne_nil] using d j' HJ' hk2 hk3

theorem handles_step_iff (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) ↔
      Handles S (i.val+1) R (k+1) ∧ ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k :=
  ⟨fun h => ⟨handles_step_skip S i R (k+1) h,handles_step_use S i R k h⟩,
    fun ⟨ha,hb⟩ => handles_step_join S i R k ha hb⟩

end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem rank_above_iff (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ) :
    (k : ℕ∞) < gameRank S i R ↔ Handles S i R k := by
  constructor
  · intro h
    by_contra hn
    have H : gameRank S i R ≤ (k:ℕ∞) :=
      (iInf_le _ k).trans (iInf_le _ hn)
    exact (not_le_of_gt h) H
  · intro H
    rw [← ENat.natCast_add_one_le_iff]
    apply le_iInf
    intro m
    apply le_iInf
    intro hn
    have lt : k < m := by
      by_contra hn'
      exact hn (handles_rec_mono S i (fun _ h => h) (le_of_not_gt hn') H)
    exact_mod_cast Nat.succ_le_iff.mpr lt

theorem gameRank_at_end (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (h : N ≤ i) :
    gameRank S i R = ⊤ := by
  apply eq_top_iff.mpr
  rw [← ENat.iSup_natCast]
  exact iSup_le (fun k => ((rank_above_iff S i R k).mpr (handles_past S i R k h)).le)

theorem enat_le_by_threshold (a b : ℕ∞) (h : ∀ k : ℕ, (k : ℕ∞) < a → (k : ℕ∞) < b) : a ≤ b := by
  by_contra hn
  have H := lt_of_not_ge hn
  have hb : b ≠ ⊤ := ne_top_of_lt H
  have E := ENat.natCast_toNat hb
  have J := h b.toNat (by simpa only [E] using H)
  exact lt_irrefl b (by simpa only [E] using J)

theorem gameRank_mono_set (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)} (h : R ⊆ R') :
    gameRank S i R ≤ gameRank S i R' := by
  apply enat_le_by_threshold
  intro k H
  exact (rank_above_iff S i R' k).mpr (handles_rec_mono S i h le_rfl ((rank_above_iff S i R k).mp H))

theorem gameBadRank_le (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameBadRank S i R ≤ gameRank S (i.val+1) R := by
  exact Finset.sup_le (fun r _ => gameRank_mono_set S _ (Finset.erase_subset _ _))

theorem gameRank_rec (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameRank S i.val R = min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
  have H (k : ℕ) : (k : ℕ∞) < gameRank S i.val R ↔
      (k : ℕ∞) < min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
    rw [rank_above_iff,lt_min_iff,rank_above_iff]
    cases k with
    | zero =>
      have A : Handles S i.val R 0 := handles_zero S i.val R
      have B : Handles S (i.val+1) R 0 := handles_zero S (i.val+1) R
      have C : ((0:ℕ) : ℕ∞) < 1+gameBadRank S i R := lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right bot_le)
      simp [A,B,C]
    | succ k =>
      rw [handles_step_iff]
      have E : (↑(k+1) : ℕ∞) < 1+gameBadRank S i R ↔ (k : ℕ∞) < gameBadRank S i R := by
        rw [ENat.natCast_add]
        change (k:ℕ∞)+1 < 1+gameBadRank S i R ↔ _
        rw [add_comm (k:ℕ∞) 1]
        exact ENat.add_lt_add_iff_left (by simp)
      rw [E,gameBadRank,Finset.lt_sup_iff]
      simp_rw [rank_above_iff]
  exact le_antisymm (enat_le_by_threshold _ _ (fun k => (H k).mp))
    (enat_le_by_threshold _ _ (fun k => (H k).mpr))

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem rk_mass_pos (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    0 < (I.P i x y).toReal := by
  exact ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)

theorem rk_mass_sum (I : Instance N q) (i : Fin N) (x : Bool) :
    (∑ y, (I.P i x y).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
  have E : (∑ y : I.α i, I.P i x y) = 1 := by
    calc
      _ = ∑' y : I.α i, I.P i x y := (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm
      _ = 1 := (I.P i x).tsum_coe
  rw [E, ENNReal.toReal_one]

theorem rk_KL_positive (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  let p (y : I.α i) := (I.P i x y).toReal
  let r (y : I.α i) := (I.P i (!x) y).toReal
  have hp (y) : 0 < p y := rk_mass_pos I i x y
  have hr (y) : 0 < r y := rk_mass_pos I i (!x) y
  have hdiv (y) : 0 < r y / p y := div_pos (hr y) (hp y)
  have pdiff : ∃ y, r y ≠ p y := by
    by_contra h
    push_neg at h
    have H : I.P i (!x) = I.P i x := by
      ext y
      exact (ENNReal.toReal_eq_toReal_iff' ((I.P i (!x)).apply_ne_top y) ((I.P i x).apply_ne_top y)).mp (h y)
    cases x
    · exact I.P_ne i H.symm
    · exact I.P_ne i H
  obtain ⟨y,hy⟩ := pdiff
  have hd : r y / p y ≠ 1 := by
    intro he
    exact hy (by linarith [(div_eq_iff (hp y).ne').1 he])
  have hs : (∑ y, p y * Real.log (r y/p y)) < ∑ y, (r y-p y) := by
    apply Finset.sum_lt_sum
    · intro z hz
      have E := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hdiv z)) (hp z).le
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp z).ne'] using E
    · refine ⟨y,Finset.mem_univ _,?_⟩
      have E := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hdiv y) hd) (hp y)
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp y).ne'] using E
  have h0 : (∑ y, (r y - p y)) = 0 := by
    rw [Finset.sum_sub_distrib,rk_mass_sum I i (!x),rk_mass_sum I i x,sub_self]
  rw [h0] at hs
  unfold D
  change 0 < ∑ y, p y * Real.log (p y/r y)
  simp_rw [show ∀ z, p z/r z = (r z/p z)⁻¹ from fun z => by field_simp, Real.log_inv,mul_neg,Finset.sum_neg_distrib]
  linarith

theorem rk_A_pos (I : Instance N q) (i : Fin N) : 0 < A I i := by
  unfold A
  exact mul_pos (I.c_pos i) (add_pos (div_pos (I.prior_pos i) (rk_KL_positive I i true))
    (div_pos (sub_pos.mpr (I.prior_lt_one i)) (rk_KL_positive I i false)))
end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem rank_stage_le_next (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) :
    rank I i R ≤ rank I (i+1) R := by
  by_cases h : i < N
  · have H := gameRank_rec I.S ⟨i,h⟩ R
    change rank I i R = min (rank I (i+1) R) (1+db I ⟨i,h⟩ R) at H
    rw [H]
    exact min_le_left _ _
  · rw [show rank I (i+1) R = ⊤ from gameRank_at_end I.S (i+1) R (by omega)]
    exact le_top

theorem rank_stage_mono (I : Instance N q) (R : Finset (Fin q)) :
    Monotone fun i => rank I i R :=
  monotone_nat_of_le_succ (rank_stage_le_next I R)

theorem rank_le_bad_add (I : Instance N q) (R : Finset (Fin q)) (j : Fin N) :
    rank I j.val R ≤ db I j R+1 := by
  have H := gameRank_rec I.S j R
  change rank I j.val R = min _ _ at H
  rw [H]
  simpa [add_comm,db] using
    (min_le_right (gameRank I.S (j.val+1) R) (1+gameBadRank I.S j R))

theorem C_at_step (I : Instance N q) (R : Finset (Fin q)) (i : Fin N) (hn : rank I i.val R ≠ ⊤) :
    C I i.val R =
      (if rank I (i.val+1) R = rank I i.val R then C I (i.val+1) R else 0) +
      (if db I i R+1 = rank I i.val R then A I i else 0) := by
  rw [C.eq_def,dif_pos i.isLt,if_neg hn]

theorem finite_rank_is_stage (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) {d : ℕ}
    (hn : rank I i R = d) : i < N := by
  by_contra hl
  have H : rank I i R = ⊤ := gameRank_at_end I.S i R (Nat.le_of_not_gt hl)
  exact ENat.natCast_ne_top d (hn.symm.trans H)

theorem C_positive_of_finite (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) (d : ℕ)
    (hn : rank I i R = d) : 0 < C I i R := by
  have hi := finite_rank_is_stage I R i hn
  let j : Fin N := ⟨i,hi⟩
  have hnot : rank I i R ≠ ⊤ := hn ▸ ENat.natCast_ne_top d
  rw [C_at_step I R j hnot]
  by_cases H : rank I (i+1) R = rank I i R
  · rw [if_pos H]
    have K := C_positive_of_finite I R (i+1) d (H.trans hn)
    have h0 : 0 ≤ (if db I j R+1 = rank I i R then A I j else 0) := by
      split
      · exact (rk_A_pos I j).le
      · exact le_rfl
    linarith
  · have E : db I j R+1 = rank I i R := by
      have L := rank_stage_le_next I R i
      have H' : rank I i R < rank I (i+1) R := lt_of_le_of_ne L (Ne.symm H)
      have V : rank I i R = min (rank I (i+1) R) (db I j R+1) := by
        have RR := gameRank_rec I.S j R
        change rank I i R = min (rank I (i+1) R) (1+db I j R) at RR
        rw [add_comm (db I j R) 1]
        exact RR
      exact (min_eq_right_iff.mpr (by
        by_contra hf
        rw [min_eq_left (le_of_lt (lt_of_not_ge hf))] at V
        exact H V.symm)).symm.trans V.symm
    rw [if_neg H,if_pos E,zero_add]
    exact rk_A_pos I j
termination_by N-i
decreasing_by omega

end CausalFailureRank
end

section
open Filter Topology Asymptotics
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank

theorem iterLog_next (d : ℕ) (t : ℝ) : iterLog (d+1) t = Real.log (iterLog d t) := by
  simp [iterLog,Function.iterate_succ_apply']

theorem iterLog_atTop (d : ℕ) : Tendsto (iterLog d) atTop atTop := by
  induction d with
  | zero => exact tendsto_id
  | succ d ih =>
    change Tendsto (fun t => iterLog (d+1) t) atTop atTop
    simp_rw [iterLog_next]
    exact Real.tendsto_log_atTop.comp ih

theorem iterLog_eventually_pos (d : ℕ) : ∀ᶠ t : ℝ in atTop, 0 < iterLog d t :=
  (iterLog_atTop d).eventually_gt_atTop 0

theorem iterLog_step_ratio (d : ℕ) :
    Tendsto (fun t => iterLog (d+1) t/iterLog d t) atTop (𝓝 0) := by
  have H := (isLittleO_iff_tendsto' (f := Real.log) (g := fun t : ℝ => t)
    (Filter.Eventually.of_forall fun x hx => by simp [hx])).mp Real.isLittleO_log_id_atTop
  simpa only [Function.comp_def,iterLog_next] using H.comp (iterLog_atTop d)

theorem iterLog_ratio_zero {k d : ℕ} (H : k < d) :
    Tendsto (fun t => iterLog d t/iterLog k t) atTop (𝓝 0) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : k=d
    · subst k
      exact iterLog_step_ratio d
    · have hlt : k < d := by omega
      have W := (iterLog_step_ratio d).mul (ih hlt)
      rw [zero_mul] at W
      apply W.congr'
      filter_upwards [iterLog_eventually_pos d] with t hp
      field_simp [hp.ne']

def Scaled (f : ℝ → ℝ) (d : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun t => f t/iterLog d t) atTop (𝓝 a)

theorem scaled_scale_zero {f : ℝ → ℝ} {a : ℝ} {k d : ℕ} (H : Scaled f d a) (h : k < d) :
    Scaled f k 0 := by
  have E := H.mul (iterLog_ratio_zero h)
  rw [mul_zero] at E
  apply E.congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  field_simp [hp.ne']

theorem scaled_add {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => f t+g t) d (a+b) := by
  simpa only [Scaled,add_div] using H.add K

theorem scaled_sub {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => f t-g t) d (a-b) := by
  simpa only [Scaled,sub_div] using H.sub K

theorem scaled_congr {f g : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (E : f =ᶠ[atTop] g) :
    Scaled g d a := by
  apply H.congr'
  filter_upwards [E] with t h
  simp [h]

theorem scaled_eventual_compare {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ}
    (H : Scaled f d a) (K : Scaled g d b) (h : a < b) :
    ∀ᶠ t : ℝ in atTop, f t < g t := by
  filter_upwards [H.eventually_lt K h,iterLog_eventually_pos d] with t he hp
  exact (div_lt_div_iff_of_pos_right hp).mp he

theorem scaled_min {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => min (f t) (g t)) d (min a b) := by
  apply (H.min K).congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact ((strictMono_div_right_of_pos hp).monotone.map_min).symm

theorem scaled_zero_const (d : ℕ) : Scaled (fun _ => 0) d 0 := by
  unfold Scaled
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))

theorem scaled_self (d : ℕ) : Scaled (iterLog d) d 1 := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact (div_self hp.ne').symm

theorem scaled_identity : Scaled (fun t => t) 0 1 := scaled_self 0

theorem scaled_tends_atTop {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Tendsto f atTop atTop := by
  have E : Tendsto (fun t => (f t/iterLog d t)*iterLog d t) atTop atTop :=
    H.pos_mul_atTop ha (iterLog_atTop d)
  apply E.congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact div_mul_cancel₀ _ hp.ne'

theorem scaled_log {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Scaled (fun t => Real.log (f t)) (d+1) 1 := by
  have P := (scaled_tends_atTop H ha).eventually_gt_atTop 0
  have M : Tendsto (fun t => Real.log (f t/iterLog d t)) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp H
  have Z := M.div_atTop (iterLog_atTop (d+1))
  have C := (scaled_self (d+1)).add Z
  rw [add_zero] at C
  apply C.congr'
  filter_upwards [P,iterLog_eventually_pos d,iterLog_eventually_pos (d+1)] with t hf hd hs
  rw [Real.log_div hf.ne' hd.ne']
  change iterLog (d+1) t/iterLog (d+1) t +
      (Real.log (f t)-Real.log (iterLog d t))/iterLog (d+1) t =
      Real.log (f t)/iterLog (d+1) t
  rw [← add_div,iterLog_next]
  ring

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem pointMass_real_pos (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    0 < (I.P i x y).toReal := by
  exact ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)

theorem pointMass_real_sum (I : Instance N q) (i : Fin N) (x : Bool) :
    (∑ y, (I.P i x y).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
  have E : (∑ y : I.α i, I.P i x y) = 1 := by
    calc
      _ = ∑' y : I.α i, I.P i x y := (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm
      _ = 1 := (I.P i x).tsum_coe
  rw [E, ENNReal.toReal_one]

theorem KL_positive (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  let p (y : I.α i) := (I.P i x y).toReal
  let r (y : I.α i) := (I.P i (!x) y).toReal
  have hp (y) : 0 < p y := pointMass_real_pos I i x y
  have hr (y) : 0 < r y := pointMass_real_pos I i (!x) y
  have hdiv (y) : 0 < r y / p y := div_pos (hr y) (hp y)
  have pdiff : ∃ y, r y ≠ p y := by
    by_contra h
    push_neg at h
    have H : I.P i (!x) = I.P i x := by
      ext y
      exact (ENNReal.toReal_eq_toReal_iff' ((I.P i (!x)).apply_ne_top y) ((I.P i x).apply_ne_top y)).mp (h y)
    cases x
    · exact I.P_ne i H.symm
    · exact I.P_ne i H
  obtain ⟨y,hy⟩ := pdiff
  have hd : r y / p y ≠ 1 := by
    intro he
    exact hy (by linarith [(div_eq_iff (hp y).ne').1 he])
  have hs : (∑ y, p y * Real.log (r y/p y)) < ∑ y, (r y-p y) := by
    apply Finset.sum_lt_sum
    · intro z hz
      have E := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hdiv z)) (hp z).le
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp z).ne'] using E
    · refine ⟨y,Finset.mem_univ _,?_⟩
      have E := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hdiv y) hd) (hp y)
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp y).ne'] using E
  have h0 : (∑ y, (r y - p y)) = 0 := by
    rw [Finset.sum_sub_distrib,pointMass_real_sum I i (!x),pointMass_real_sum I i x,sub_self]
  rw [h0] at hs
  unfold D
  change 0 < ∑ y, p y * Real.log (p y/r y)
  simp_rw [show ∀ z, p z/r z = (r z/p z)⁻¹ from fun z => by field_simp, Real.log_inv,mul_neg,Finset.sum_neg_distrib]
  linarith

noncomputable def boolPrior (I : Instance N q) (i : Fin N) (x : Bool) : ℝ :=
  if x then I.prior i else 1-I.prior i

noncomputable def historyMass (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) : ℝ :=
  boolPrior I i x * (ys.map fun y => (I.P i x y).toReal).prod

theorem boolPrior_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < boolPrior I i x := by
  cases x <;> simp [boolPrior, I.prior_pos i, I.prior_lt_one i, sub_pos]

theorem historyMass_pos (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    0 < historyMass I i x ys := by
  unfold historyMass
  apply mul_pos (boolPrior_pos I i x)
  induction ys with
  | nil => simp
  | cons y ys ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (pointMass_real_pos I i x y) ih

theorem posterior_of_masses (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    posterior I i ys = historyMass I i true ys/(historyMass I i true ys + historyMass I i false ys) := by
  rfl

theorem one_sub_posterior (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    1 - posterior I i ys = historyMass I i false ys/(historyMass I i true ys + historyMass I i false ys) := by
  rw [posterior_of_masses]
  have h := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  field_simp [h.ne']
  ring

noncomputable def logOdds (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) : ℝ :=
  Real.log (historyMass I i x ys / historyMass I i (!x) ys)

noncomputable def logIncrement (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) : ℝ :=
  Real.log ((I.P i x y).toReal / (I.P i (!x) y).toReal)

theorem historyMass_append_singleton (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) (y : I.α i) :
    historyMass I i x (ys ++ [y]) = historyMass I i x ys * (I.P i x y).toReal := by
  simp [historyMass,List.prod_append,mul_assoc]

theorem logOdds_step (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) (y : I.α i) :
    logOdds I i x (ys ++ [y]) = logOdds I i x ys + logIncrement I i x y := by
  unfold logOdds logIncrement
  rw [historyMass_append_singleton,historyMass_append_singleton,mul_div_mul_comm,
    Real.log_mul (div_pos (historyMass_pos I i x ys) (historyMass_pos I i (!x) ys)).ne'
      (div_pos (pointMass_real_pos I i x y) (pointMass_real_pos I i (!x) y)).ne']

theorem logOdds_alive_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (ys : List (I.α i)) (h : sprtRule I i p ys = none) :
    logOdds I i x ys ≤ Real.log (1/p) := by
  classical
  have hn : p < min (posterior I i ys) (1-posterior I i ys) := by
    unfold sprtRule at h
    split at h
    · contradiction
    · exact lt_of_not_ge (by assumption)
  rw [lt_min_iff,one_sub_posterior,posterior_of_masses] at hn
  let a := historyMass I i x ys
  let b := historyMass I i (!x) ys
  have ha : 0 < a := historyMass_pos I i x ys
  have hb : 0 < b := historyMass_pos I i (!x) ys
  have hb' : p < b/(a+b) := by
    cases x
    · simpa [a,b,add_comm] using hn.1
    · simpa [a,b] using hn.2
  have C : p*(a+b) < b := (lt_div_iff₀ (add_pos ha hb)).mp hb'
  have A : p*a ≤ b := by nlinarith [mul_pos hp hb]
  apply Real.log_le_log (div_pos ha hb)
  exact (div_le_div_iff₀ hb hp).2 (by simpa [mul_comm] using A)

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def clippedDuration {α : Type} (rule : List α → Option Bool)
    (tape : ℕ → α) (n : ℕ) : ℕ :=
  if h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome then Nat.find h else n

theorem clipped_le {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    clippedDuration rule tape n ≤ n := by
  unfold clippedDuration
  split
  next h => exact (Nat.find_spec h).1
  · exact le_rfl

theorem clipped_before {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ)
    (hk : k < clippedDuration rule tape n) : rule (tapePrefix tape k) = none := by
  have H : k ≤ n := hk.le.trans (clipped_le rule tape n)
  by_contra hn
  have hn' : (rule (tapePrefix tape k)).isSome := Option.isSome_iff_ne_none.mpr hn
  unfold clippedDuration at hk
  split at hk
  next h => exact Nat.find_min h hk ⟨H,hn'⟩
  next h => exact h ⟨k,H,hn'⟩

theorem clipped_eq_min {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℕ∞) = min (stopTime rule tape) n := by
  classical
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · rw [stopTime,dif_pos H]
    by_cases M : Nat.find H ≤ n
    · have h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := ⟨_,M,Nat.find_spec H⟩
      rw [clippedDuration,dif_pos h,min_eq_left (by exact_mod_cast M)]
      congr 1
      exact le_antisymm (Nat.find_min' h ⟨M,Nat.find_spec H⟩) (Nat.find_min' H (Nat.find_spec h).2)
    · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := by
        rintro ⟨k,hk,hS⟩
        exact M ((Nat.find_min' H hS).trans hk)
      rw [clippedDuration,dif_neg h,min_eq_right (by exact_mod_cast (not_le.mp M).le)]
  · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := fun ⟨k,_,Hk⟩ => H ⟨k,Hk⟩
    rw [clippedDuration,dif_neg h,stopTime,dif_neg H,min_eq_right le_top]

theorem tapePrefix_step {α : Type} (tape : ℕ → α) (k : ℕ) :
    tapePrefix tape (k+1) = tapePrefix tape k ++ [tape k] := by
  simp [tapePrefix,List.range_succ,List.map_append]

theorem logOdds_prefix_walk (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (k : ℕ) :
    logOdds I i x (tapePrefix tape k) =
      logOdds I i x [] + ∑ j ∈ Finset.range k, logIncrement I i x (tape j) := by
  induction k with
  | zero => simp [tapePrefix]
  | succ k ih =>
    rw [tapePrefix_step,logOdds_step,ih,Finset.sum_range_succ,add_assoc]

noncomputable def maxIncrement (I : Instance N q) (i : Fin N) : ℝ :=
  ∑ x : Bool, ∑ y : I.α i, |logIncrement I i x y|

theorem maxIncrement_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ maxIncrement I i := by
  unfold maxIncrement
  positivity

theorem increment_le_max (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    logIncrement I i x y ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_)
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem stopped_walk_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (hP : p ≤ 1) (tape : ℕ → I.α i) (n : ℕ) :
    (∑ j ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape j)) ≤ Real.log (1/p) + (maxIncrement I i + |logOdds I i x []|) := by
  generalize he : clippedDuration (sprtRule I i p) tape n = t
  cases t with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have hlog := Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa using hP))
    linarith [maxIncrement_nonneg I i,abs_nonneg (logOdds I i x [])]
  | succ k =>
    have H := clipped_before (sprtRule I i p) tape n k (by rw [he]; omega)
    have C := logOdds_alive_le I i x p hp (tapePrefix tape k) H
    rw [logOdds_prefix_walk I i x tape k] at C
    have B := increment_le_max I i x (tape k)
    rw [Finset.sum_range_succ]
    linarith [neg_abs_le (logOdds I i x [])]

end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

def prefixFiber {α : Type} (tape : ℕ → α) (n : ℕ) : Set (ℕ → α) :=
  {ω | tapePrefix ω n = tapePrefix tape n}

theorem prefixFiber_pi {α : Type} (tape : ℕ → α) (n : ℕ) :
    prefixFiber tape n = (↑(Finset.range n) : Set ℕ).pi (fun j => {tape j}) := by
  ext ω
  simp [prefixFiber,tapePrefix,List.map_inj_left]

theorem prefixFiber_meas {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (tape : ℕ → α) (n : ℕ) : MeasurableSet (prefixFiber tape n) := by
  rw [prefixFiber_pi]
  exact MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ => measurableSet_singleton _)

theorem iid_prefixFiber (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    iidLaw I i x (prefixFiber tape n) = ∏ j ∈ Finset.range n, I.P i x (tape j) := by
  unfold iidLaw
  rw [prefixFiber_pi,Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton (tape j))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem tapePrefix_prod {α β : Type} [CommMonoid β] (tape : ℕ → α) (f : α → β) (n : ℕ) :
    ((tapePrefix tape n).map f).prod = ∏ j ∈ Finset.range n, f (tape j) := by
  induction n with
  | zero => simp [tapePrefix]
  | succ k ih => rw [tapePrefix_step,List.map_append,List.prod_append,ih,Finset.prod_range_succ]; simp

theorem iid_prefixFiber_real (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (iidLaw I i x (prefixFiber tape n)).toReal =
      ((tapePrefix tape n).map fun y => (I.P i x y).toReal).prod := by
  rw [iid_prefixFiber, ENNReal.toReal_prod,tapePrefix_prod]

theorem stage_prefix_atom (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (stageLaw I i) (({x} : Set Bool) ×ˢ prefixFiber tape n) =
      ENNReal.ofReal (historyMass I i x (tapePrefix tape n)) := by
  have E := iid_prefixFiber_real I i x tape n
  have ht : iidLaw I i x (prefixFiber tape n) ≠ ⊤ := measure_ne_top _ _
  rw [stageLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.prod_prod,Measure.prod_prod]
  rw [historyMass,← E,ENNReal.ofReal_mul (boolPrior_pos I i x).le,ENNReal.ofReal_toReal ht]
  cases x <;> simp [boolPrior]

theorem iid_coordinate_map (I : Instance N q) (i : Fin N) (x : Bool) (j : ℕ) :
    (iidLaw I i x).map (fun tape => tape j) = (I.P i x).toMeasure := by
  unfold iidLaw
  exact Measure.infinitePi_map_eval _ j

theorem iid_coordinates_indep (I : Instance N q) (i : Fin N) (x : Bool) :
    iIndepFun (fun (j : ℕ) (tape : ℕ → I.α i) => tape j) (iidLaw I i x) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)).mpr
  rw [show (fun (ω : ℕ → I.α i) j => ω j) = id by rfl, Measure.map_id]
  simp_rw [iid_coordinate_map]
  rfl

theorem clipped_least_guard {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ) :
    k < clippedDuration rule tape n ↔ k < n ∧ ∀ j ≤ k, rule (tapePrefix tape j) = none := by
  constructor
  · intro h
    exact ⟨h.trans_le (clipped_le rule tape n),fun j hj => clipped_before rule tape n j (hj.trans_lt h)⟩
  · rintro ⟨h,hj⟩
    unfold clippedDuration
    split
    next H =>
      by_contra hn
      have hh := Nat.find_spec H
      simp only [hj _ (Nat.le_of_not_gt hn),Option.isSome_none,Bool.false_eq_true] at hh
      exact hh.2
    next H => exact h

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem sprt_wrong_mass_le (I : Instance N q) (i : Fin N) (p : ℝ) (ys : List (I.α i))
    (x : Bool) (hc : sprtRule I i p ys = some x) :
    historyMass I i (!x) ys ≤ p*(historyMass I i true ys + historyMass I i false ys) := by
  let a := historyMass I i true ys
  let b := historyMass I i false ys
  have H : 0 < a+b := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  unfold sprtRule at hc
  split at hc
  next ok =>
    injection hc with h
    have e₁ : posterior I i ys = a/(a+b) := posterior_of_masses I i ys
    have e₂ : 1 - posterior I i ys = b/(a+b) := one_sub_posterior I i ys
    cases x
    · have hp : posterior I i ys < 1/2 := lt_of_not_ge (of_decide_eq_false h)
      have HH : posterior I i ys ≤ 1 - posterior I i ys := by linarith
      rw [min_eq_left HH,e₁] at ok
      exact (div_le_iff₀ H).mp ok
    · have hp : (1/2 : ℝ) ≤ posterior I i ys := of_decide_eq_true h
      have HH : 1-posterior I i ys ≤ posterior I i ys := by linarith
      rw [min_eq_right HH,e₂] at ok
      exact (div_le_iff₀ H).mp ok
  next hn => contradiction

theorem sprt_wrong_atom_le (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 ≤ p)
    (tape : ℕ → I.α i) (n : ℕ) (x : Bool) (hc : sprtRule I i p (tapePrefix tape n) = some x) :
    (stageLaw I i) (({!x} : Set Bool) ×ˢ prefixFiber tape n) ≤
      ENNReal.ofReal p * ((stageLaw I i) (({true} : Set Bool) ×ˢ prefixFiber tape n) +
        (stageLaw I i) (({false} : Set Bool) ×ˢ prefixFiber tape n)) := by
  rw [stage_prefix_atom,stage_prefix_atom,stage_prefix_atom,
    ← ENNReal.ofReal_add (historyMass_pos I i true _).le (historyMass_pos I i false _).le,
    ← ENNReal.ofReal_mul hp]
  exact ENNReal.ofReal_le_ofReal (sprt_wrong_mass_le I i p _ x hc)

theorem identicalPrefix_before {α : Type} (u v : ℕ → α) (m n : ℕ) (hle : m ≤ n)
    (h : tapePrefix u n = tapePrefix v n) : tapePrefix u m = tapePrefix v m := by
  unfold tapePrefix at *
  rw [List.map_inj_left] at h ⊢
  intro j hj
  exact h j (List.mem_range.mpr ((List.mem_range.mp hj).trans_le hle))

theorem first_stop_prefix_decision {α : Type} (rule : List α → Option Bool)
    (tape t : ℕ → α) (n : ℕ) (x : Bool) (h : rule (tapePrefix tape n) = some x)
    (hbefore : ∀ j < n, rule (tapePrefix tape j) = none) (hp : t ∈ prefixFiber tape n) :
    decisionOf rule t = some x := by
  have hcur : rule (tapePrefix t n) = some x := hp ▸ h
  have H : ∃ k, (rule (tapePrefix t k)).isSome := ⟨n,by simp [hcur]⟩
  have hfind : Nat.find H = n := by
    refine le_antisymm (Nat.find_min' H (by simp [hcur])) ?_
    by_contra ht
    have hl := Nat.find_spec H
    have HB := identicalPrefix_before t tape (Nat.find H) n (Nat.le_of_not_ge ht) hp
    rw [HB,hbefore _ (Nat.lt_of_not_ge ht)] at hl
    simp at hl
  rw [decisionOf,dif_pos H,hfind,hcur]

end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def sampleFlag {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (k : ℕ) : ℝ :=
  if ∀ j ≤ k, rule (tapePrefix tape j) = none then 1 else 0

def extendFin {α : Type} {k : ℕ} (a : α) (x : Fin k → α) (j : ℕ) : α :=
  if h : j < k then x ⟨j,h⟩ else a

theorem sampleFlag_local {α : Type} (rule : List α → Option Bool) (x y : ℕ → α) (k : ℕ)
    (h : ∀ j < k, x j = y j) : sampleFlag rule x k = sampleFlag rule y k := by
  have E (j : ℕ) (hj : j ≤ k) : tapePrefix x j = tapePrefix y j := by
    exact List.map_inj_left.mpr fun t ht => h t ((List.mem_range.mp ht).trans_le hj)
  unfold sampleFlag
  congr 1
  exact propext (forall_congr' fun j => forall_congr' fun hj => by rw [E j hj])

theorem sampleFlag_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (k : ℕ) :
    Measurable fun tape : ℕ → α => sampleFlag rule tape k := by
  let F (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mF : Measurable F := measurable_of_countable _
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = F ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact mF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem sampleFlag_indep {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (g : α → ℝ) (k : ℕ) (μ : Measure (ℕ → α))
    (hind : iIndepFun (fun (t : ℕ) (ω : ℕ → α) => ω t) μ) :
    IndepFun (fun tape : ℕ → α => sampleFlag rule tape k) (fun tape : ℕ → α => g (tape k)) μ := by
  let A := Finset.range k
  let B : Finset ℕ := {k}
  have HH : Disjoint A B := by simp [A,B]
  let f (z : A → α) (t : Fin k) := z ⟨t,Finset.mem_range.mpr t.isLt⟩
  let G (z : B → α) := z ⟨k,Finset.mem_singleton_self k⟩
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hg : Measurable G := measurable_pi_apply _
  let Y (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mY : Measurable Y := measurable_of_countable _
  have hG : Measurable g := measurable_of_countable _
  have H := ((hind.indepFun_finset A B HH (fun _ => measurable_pi_apply _)).comp hf hg).comp mY hG
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = Y ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact H

theorem sampleFlag_sum {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ)
    (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, sampleFlag rule tape k * g k) =
      ∑ k ∈ Finset.range (clippedDuration rule tape n), g k := by
  let m := clippedDuration rule tape n
  have hm := clipped_le rule tape n
  calc
    _ = ∑ k ∈ Finset.range n, if k < m then g k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      have H : k < m ↔ ∀ j ≤ k, rule (tapePrefix tape j) = none :=
        (clipped_least_guard rule tape n k).trans (and_iff_right h)
      by_cases hK : k < m <;> simp [sampleFlag,← H,hK]
    _ = ∑ k ∈ Finset.range m, if k < m then g k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
      intro k _ h
      rw [if_neg (by simpa only [Finset.mem_range] using h)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k h
      rw [if_pos (Finset.mem_range.mp h)]

theorem logIncrement_abs_le (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    |logIncrement I i x y| ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem iid_increment_mean (I : Instance N q) (i : Fin N) (x : Bool) (k : ℕ) :
    (∫ tape, logIncrement I i x (tape k) ∂iidLaw I i x) = D I i x := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_countable (logIncrement I i x)).aestronglyMeasurable, iid_coordinate_map]
  rw [integral_fintype .of_finite]
  unfold D
  congr with y
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem iid_wald_clipped (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (n : ℕ) :
    (∫ tape, ∑ k ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape k) ∂iidLaw I i x) =
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) * D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fM : ∀ k, Measurable (F k) := sampleFlag_meas a rule
  have gM (k : ℕ) : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
  have fB (k : ℕ) (tape : ℕ → I.α i) : ‖F k tape‖ ≤ 1 := by
    unfold F sampleFlag
    split <;> norm_num
  have fI (k : ℕ) : Integrable (F k) μ := (integrable_const (1 : ℝ)).mono'
    (fM k).aestronglyMeasurable (Eventually.of_forall fun tape => by simpa using fB k tape)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    apply (integrable_const (maxIncrement I i)).mono' ((fM k).mul (gM k)).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    exact (mul_le_mul_of_nonneg_right (fB k tape) (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  have E1 (tape : ℕ → I.α i) :
      (∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k)) =
        ∑ k ∈ Finset.range n, F k tape * G k tape :=
    (sampleFlag_sum rule tape n (fun k => logIncrement I i x (tape k))).symm
  have E2 (tape : ℕ → I.α i) : (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, F k tape := by
    have H := (sampleFlag_sum rule tape n (fun _ => 1)).symm
    simpa [F] using H
  change (∫ tape, ∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k) ∂μ) =
    (∫ tape, (clippedDuration rule tape n : ℝ) ∂μ) * D I i x
  simp_rw [E1,E2]
  rw [integral_finset_sum _ (fun k _ => fgI k),integral_finset_sum _ (fun k _ => fI k),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have H := sampleFlag_indep a rule (logIncrement I i x) k μ (iid_coordinates_indep I i x)
  rw [H.integral_fun_mul_eq_mul_integral (fM k).aestronglyMeasurable (gM k).aestronglyMeasurable]
  rw [iid_increment_mean]

theorem iid_clipped_real_cost (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) (n : ℕ) :
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) ≤
      (Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let μ := iidLaw I i x
  let rule := sprtRule I i p
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    have fM : Measurable (F k) := sampleFlag_meas a rule k
    have gM : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
    apply (integrable_const (maxIncrement I i)).mono' (fM.mul gM).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    have fB : ‖F k tape‖ ≤ 1 := by unfold F sampleFlag; split <;> norm_num
    exact (mul_le_mul_of_nonneg_right fB (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  let C := Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)
  have hC : ∀ tape, (∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) ≤ C := by
    intro tape
    have H := stopped_walk_le I i x p hp hP tape n
    have B : |logOdds I i x []| ≤ ∑ b : Bool, |logOdds I i b []| :=
      Finset.single_le_sum (f := fun b : Bool => |logOdds I i b []|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    exact H.trans (add_le_add_right (add_le_add_right B _) _)
  have EI : Integrable (fun tape => ∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) μ := by
    simp_rw [← sampleFlag_sum rule _ n]
    exact integrable_finset_sum _ (fun k _ => fgI k)
  have Hb := integral_mono_ae EI (integrable_const C) (Eventually.of_forall hC)
  rw [iid_wald_clipped I i x p n] at Hb
  apply (le_div_iff₀ (KL_positive I i x)).2
  simpa only [integral_const,probReal_univ,one_smul] using Hb

end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem clipped_real_repr {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, sampleFlag rule tape k := by
  simpa using (sampleFlag_sum rule tape n (fun _ => 1)).symm

theorem clipped_real_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ℝ) := by
  simp_rw [clipped_real_repr]
  exact Finset.measurable_fun_sum _ (fun j _ => sampleFlag_meas a rule j)

theorem clipped_nat_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ENNReal) := by
  simp_rw [← ENNReal.ofReal_natCast]
  exact (clipped_real_meas a rule n).ennreal_ofReal

theorem clipped_ennreal_sup {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    (⨆ n, (clippedDuration rule tape n : ENNReal)) = (stopTime rule tape : ENNReal) := by
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · have E : stopTime rule tape = (Nat.find H : ℕ∞) := by rw [stopTime,dif_pos H]
    rw [E,ENat.toENNReal_coe]
    apply le_antisymm
    · apply iSup_le
      intro n
      have hh := (clipped_eq_min rule tape n).le.trans (min_le_left _ _)
      rw [E] at hh
      exact_mod_cast hh
    · have hh := clipped_eq_min rule tape (Nat.find H)
      rw [E,min_self] at hh
      have J : clippedDuration rule tape (Nat.find H) = Nat.find H := by exact_mod_cast hh
      rw [← J]
      exact le_iSup (fun n => (clippedDuration rule tape n : ENNReal)) _
  · have E : stopTime rule tape = ⊤ := by rw [stopTime,dif_neg H]
    have J (n : ℕ) : clippedDuration rule tape n = n := by
      unfold clippedDuration
      split
      next h => exact (H ⟨Nat.find h,(Nat.find_spec h).2⟩).elim
      next h => rfl
    simp_rw [J,E,ENNReal.iSup_natCast,ENat.toENNReal_top]

theorem sprt_stop_meas (I : Instance N q) (i : Fin N) (p : ℝ) :
    Measurable fun tape => (stopTime (sprtRule I i p) tape : ENNReal) := by
  obtain ⟨a,_⟩ := (I.P i true).support_nonempty
  simp_rw [← clipped_ennreal_sup (sprtRule I i p)]
  exact Measurable.iSup fun n => clipped_nat_meas a (sprtRule I i p) n

theorem iid_stop_expectation (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    (∫⁻ tape, (stopTime (sprtRule I i p) tape : ENNReal) ∂iidLaw I i x) ≤
      ENNReal.ofReal ((Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x) := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  have monot : Monotone (fun n tape => (clippedDuration rule tape n : ENNReal)) := by
    intro m n h tape
    have H : (clippedDuration rule tape m : ℕ∞) ≤ (clippedDuration rule tape n : ℕ∞) := by
      rw [clipped_eq_min,clipped_eq_min]
      exact min_le_min le_rfl (by exact_mod_cast h)
    change (clippedDuration rule tape m : ENNReal) ≤ (clippedDuration rule tape n : ENNReal)
    exact_mod_cast H
  have hm := clipped_nat_meas a rule
  change (∫⁻ tape, (stopTime rule tape : ENNReal) ∂μ) ≤ _
  simp_rw [← clipped_ennreal_sup rule]
  rw [lintegral_iSup hm monot]
  apply iSup_le
  intro n
  have int : Integrable (fun tape => (clippedDuration rule tape n : ℝ)) μ := by
    apply (integrable_const (n:ℝ)).mono' (clipped_real_meas a rule n).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖(clippedDuration rule tape n : ℝ)‖ ≤ (n:ℝ)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact
      (show (clippedDuration rule tape n : ℝ) ≤ n by exact_mod_cast clipped_le rule tape n)
  simp_rw [← ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal int
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (iid_clipped_real_cost I i x p hp hP n)

theorem iid_never_stop_zero (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    iidLaw I i x {tape | stopTime (sprtRule I i p) tape = ⊤} = 0 := by
  have h := iid_stop_expectation I i x p hp hP
  simpa only [ENat.toENNReal_eq_top] using
    measure_eq_top_of_lintegral_ne_top (sprt_stop_meas I i p).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank

def FirstStopWitness {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) (x : Bool) : Prop :=
  rule (tapePrefix tape n) = some x ∧ ∀ j < n, rule (tapePrefix tape j) = none

def StopWords {α : Type} (rule : List α → Option Bool) :=
  {ys : List α // ∃ (tape : ℕ → α) (x : Bool),
    tapePrefix tape ys.length = ys ∧ FirstStopWitness rule tape ys.length x}

noncomputable def StopWords.rep {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : ℕ → α :=
  Classical.choose ys.property

noncomputable def StopWords.winner {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : Bool :=
  Classical.choose (Classical.choose_spec ys.property)

theorem StopWords.rep_spec {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) :
    tapePrefix ys.rep ys.val.length = ys.val ∧ FirstStopWitness rule ys.rep ys.val.length ys.winner :=
  Classical.choose_spec (Classical.choose_spec ys.property)

theorem stopWitness_same_time {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    {m n : ℕ} {a b : Bool} (h : FirstStopWitness rule tape m a) (h' : FirstStopWitness rule tape n b) :
    m = n := by
  apply le_antisymm
  · by_contra hb
    have H := h.2 n (Nat.lt_of_not_ge hb)
    rw [h'.1] at H
    contradiction
  · by_contra hb
    have H := h'.2 m (Nat.lt_of_not_ge hb)
    rw [h.1] at H
    contradiction

theorem words_fiber_pairwise {α : Type} (rule : List α → Option Bool) :
    Pairwise (fun a b : StopWords rule => Disjoint (prefixFiber a.rep a.val.length)
      (prefixFiber b.rep b.val.length)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro tape ha hb
  have E : tapePrefix tape a.val.length = a.val := ha.trans a.rep_spec.1
  have E' : tapePrefix tape b.val.length = b.val := hb.trans b.rep_spec.1
  have HA : FirstStopWitness rule tape a.val.length a.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape a.val.length) = some a.winner
      rw [show tapePrefix tape a.val.length = tapePrefix a.rep a.val.length from ha]
      exact a.rep_spec.2.1
    · rw [identicalPrefix_before tape a.rep j a.val.length hj.le ha]
      exact a.rep_spec.2.2 j hj
  have HB : FirstStopWitness rule tape b.val.length b.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape b.val.length) = some b.winner
      rw [show tapePrefix tape b.val.length = tapePrefix b.rep b.val.length from hb]
      exact b.rep_spec.2.1
    · rw [identicalPrefix_before tape b.rep j b.val.length hj.le hb]
      exact b.rep_spec.2.2 j hj
  have H := stopWitness_same_time rule tape HA HB
  exact hab (Subtype.ext (E.symm.trans ((congrArg (tapePrefix tape) H).trans E')))

theorem leaf_of_finite_stop {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (hs : stopTime rule tape ≠ ⊤) :
    ∃ ys : StopWords rule, tape ∈ prefixFiber ys.rep ys.val.length := by
  have H : ∃ k, (rule (tapePrefix tape k)).isSome := by
    by_contra hn
    exact hs (by rw [stopTime,dif_neg hn])
  let n := Nat.find H
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Nat.find_spec H)
  have he : (tapePrefix tape n).length = n := by simp [tapePrefix]
  have hw : FirstStopWitness rule tape n x := by
    refine ⟨hx,fun j hj => ?_⟩
    exact not_not.mp (Option.isSome_iff_ne_none.not.mp (Nat.find_min H hj))
  have e : ∃ (t : ℕ → α) (b : Bool), tapePrefix t (tapePrefix tape n).length = tapePrefix tape n ∧
      FirstStopWitness rule t (tapePrefix tape n).length b := ⟨tape,x,by rw [he]; exact ⟨rfl,hw⟩⟩
  let ys : StopWords rule := ⟨_,e⟩
  refine ⟨ys,?_⟩
  change tapePrefix tape (tapePrefix tape n).length = tapePrefix ys.rep ys.val.length
  rw [ys.rep_spec.1,he]
end CausalFailureRank
end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem stage_never_stop_zero (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | stopTime (sprtRule I i p) w.2 = ⊤} = 0 := by
  let S : Set (ℕ → I.α i) := {w | stopTime (sprtRule I i p) w = ⊤}
  have SM : MeasurableSet S := by
    change MeasurableSet {w | stopTime (sprtRule I i p) w = ⊤}
    simp_rw [← ENat.toENNReal_eq_top]
    exact (sprt_stop_meas I i p) (measurableSet_singleton _)
  have E : {w | stopTime (sprtRule I i p) w.2 = ⊤} = (Set.univ : Set Bool) ×ˢ S := by
    ext w
    simp [S]
  rw [E,stageLaw,Measure.add_apply]
  simp [Measure.smul_apply,Measure.prod_prod,S,iid_never_stop_zero I i _ p hp hP]

theorem stage_atom_mass_split (I : Instance N q) (i : Fin N) (S : Set (ℕ → I.α i))
    (hS : MeasurableSet S) :
    stageLaw I i ((Set.univ : Set Bool) ×ˢ S) =
      stageLaw I i (({true} : Set Bool) ×ˢ S) + stageLaw I i (({false} : Set Bool) ×ˢ S) := by
  have E : ((Set.univ : Set Bool) ×ˢ S) = (({true} : Set Bool) ×ˢ S) ∪ (({false} : Set Bool) ×ˢ S) := by
    ext w
    rcases w with ⟨b,w⟩
    cases b <;> simp
  rw [E]
  apply measure_union
  · exact Set.disjoint_left.mpr (fun w h h' => by
      have A : w.1 = true := h.1
      have B : w.1 = false := h'.1
      simp [A] at B)
  · exact (measurableSet_singleton _).prod hS

theorem sprt_bayes_error (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | decisionOf (sprtRule I i p) w.2 ≠ some w.1} ≤ ENNReal.ofReal p := by
  let rule := sprtRule I i p
  letI : Countable (StopWords rule) := by unfold StopWords; infer_instance
  let μ := stageLaw I i
  let A (ys : StopWords rule) := (Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let B (ys : StopWords rule) := ({!ys.winner} : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let S : Set (Bool × (ℕ → I.α i)) := {w | stopTime rule w.2 = ⊤}
  have hA (ys : StopWords rule) : MeasurableSet (A ys) :=
    MeasurableSet.univ.prod (prefixFiber_meas ys.rep ys.val.length)
  have hB (ys : StopWords rule) : MeasurableSet (B ys) :=
    (measurableSet_singleton _).prod (prefixFiber_meas ys.rep ys.val.length)
  have dA : Pairwise (Disjoint on A) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have dB : Pairwise (Disjoint on B) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have C : {w | decisionOf rule w.2 ≠ some w.1} ⊆ S ∪ ⋃ ys, B ys := by
    intro w h
    by_cases ht : stopTime rule w.2 = ⊤
    · exact Or.inl ht
    · obtain ⟨ys,hys⟩ := leaf_of_finite_stop rule w.2 ht
      have E := first_stop_prefix_decision rule ys.rep w.2 ys.val.length ys.winner
        ys.rep_spec.2.1 ys.rep_spec.2.2 hys
      have N : w.1 ≠ ys.winner := by intro he; exact h (E.trans (congrArg some he).symm)
      have J : w.1 = !ys.winner := by
        revert N
        cases hw : w.1 <;> cases hx : ys.winner <;> decide
      exact Or.inr (mem_iUnion.mpr ⟨ys,⟨J,hys⟩⟩)
  have W (ys : StopWords rule) : μ (B ys) ≤ ENNReal.ofReal p * μ (A ys) := by
    change μ (B ys) ≤ ENNReal.ofReal p * μ ((Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length)
    rw [stage_atom_mass_split I i _ (prefixFiber_meas ys.rep ys.val.length)]
    exact sprt_wrong_atom_le I i p hp.le ys.rep ys.val.length ys.winner ys.rep_spec.2.1
  refine (measure_mono C).trans ((measure_union_le _ _).trans ?_)
  rw [stage_never_stop_zero I i p hp hP,zero_add,measure_iUnion dB hB]
  calc
    _ ≤ ∑' ys, ENNReal.ofReal p * μ (A ys) := ENNReal.tsum_le_tsum W
    _ = ENNReal.ofReal p * μ (⋃ ys, A ys) := by rw [measure_iUnion dA hA,ENNReal.tsum_mul_left]
    _ ≤ _ := by
      have H : μ (⋃ ys, A ys) ≤ 1 := (measure_mono (subset_univ _)).trans (by simp [μ])
      simpa only [mul_one] using mul_le_mul_right H (ENNReal.ofReal p)

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def deterministicTest (I : Instance N q) (i : Fin N) (R : List (I.α i) → Option Bool) :
    LocalTest I i := by
  letI : MeasurableSpace Unit := ⊤
  refine { Ω := Unit, ν := Measure.dirac (), rule := fun _ ys => R ys, measurable_rule := ?_ }
  intro ys a
  by_cases h : R ys = a
  · have H : {s : Unit | R ys = a} = univ := by ext; simp [h]
    rw [H]
    exact MeasurableSet.univ
  · have H : {s : Unit | R ys = a} = ∅ := by ext; simp [h]
    rw [H]
    exact MeasurableSet.empty

theorem alwaysStop_zero {α : Type} (b : Bool) (tape : ℕ → α) :
    stopTime (fun _ => some b) tape = 0 := by
  have H : ∃ n, (some b).isSome := ⟨0,rfl⟩
  unfold stopTime
  rw [dif_pos H]
  have E : Nat.find H = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' H (by simp))
  simp [E]

theorem J_le_penalty (I : Instance N q) (i : Fin N) (t : ℝ) :
    J I i t ≤ ENNReal.ofReal t := by
  unfold J
  refine (iInf_le _ (deterministicTest I i (fun _ => some false))).trans ?_
  have E (u : (deterministicTest I i (fun _ => some false)).Ω × (Bool × (ℕ → I.α i))) :
      stopTime ((deterministicTest I i (fun _ => some false)).rule u.1) u.2.2 = 0 :=
    alwaysStop_zero false u.2.2
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal t) (fun u => ?_)).trans ?_
  · rw [E]
    simp only [ENat.toENNReal_zero,mul_zero,zero_add]
    split <;> simp
  · rw [lintegral_const,measure_univ,mul_one]

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem J_mono (I : Instance N q) (i : Fin N) : Monotone (J I i) := by
  intro t u h
  unfold J
  apply iInf_mono
  intro τ
  apply lintegral_mono
  intro w
  exact add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _) _

theorem J_increment (I : Instance N q) (i : Fin N) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    J I i u ≤ J I i t + ENNReal.ofReal (u-t) := by
  unfold J
  rw [ENNReal.iInf_add]
  apply iInf_mono
  intro τ
  let G (w : τ.Ω × (Bool × (ℕ → I.α i))) :=
    ENNReal.ofReal (I.c i) * (stopTime (τ.rule w.1) w.2.2 : ENNReal) +
        ENNReal.ofReal t * (if decisionOf (τ.rule w.1) w.2.2 = some w.2.1 then 0 else 1)
  let μ := τ.ν.prod (stageLaw I i)
  have R : (∫⁻ w, G w ∂μ) + ENNReal.ofReal (u-t) =
      ∫⁻ w, G w + ENNReal.ofReal (u-t) ∂μ := by
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  change _ ≤ (∫⁻ w, G w ∂μ) + ENNReal.ofReal (u-t)
  rw [R]
  apply lintegral_mono
  intro w
  unfold G
  by_cases hw : decisionOf (τ.rule w.1) w.2.2 = some w.2.1
  · simp [hw]
  · simp only [hw,if_false,mul_one,add_assoc]
    rw [← ENNReal.ofReal_add ht (sub_nonneg.mpr h)]
    rw [show t+(u-t)=u by ring]

theorem J_real_mono (I : Instance N q) (i : Fin N) {t u : ℝ} (h : t ≤ u) :
    (J I i t).toReal ≤ (J I i u).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J_le_penalty I i u)) (J_mono I i h)

theorem J_real_increment (I : Instance N q) (i : Fin N) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    (J I i u).toReal ≤ (J I i t).toReal + (u-t) := by
  have H := J_increment I i ht h
  have E := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J_le_penalty I i t)
  have H' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨E,ENNReal.ofReal_ne_top⟩) H
  rwa [ENNReal.toReal_add E ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at H'

theorem J_at_zero (I : Instance N q) (i : Fin N) : J I i 0 = 0 := by
  simpa using J_le_penalty I i 0

end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem G_range (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ G I i R lam ∧ G I i R lam ≤ lam := by
  rw [G.eq_def]
  split
  next h =>
    refine ⟨le_min hlam (add_nonneg (G_range I (i+1) R lam hlam).1 ENNReal.toReal_nonneg),min_le_left _ _⟩
  next h => exact ⟨le_rfl,hlam⟩
termination_by N-i
decreasing_by omega

theorem badCont_le_lam (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    Gb I i R lam ≤ lam := by
  unfold Gb badCont
  split
  next H =>
    obtain ⟨r,hr⟩ := H
    exact (Finset.inf'_le _ hr).trans (G_range I (i.val+1) (R.erase r) lam hlam).2
  next H => exact le_rfl

theorem good_le_bad_of_antitone (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam)
    (H : Antitone fun R' : Finset (Fin q) => G I (i.val+1) R' lam) :
    G I (i.val+1) R lam ≤ Gb I i R lam := by
  unfold Gb badCont
  split
  next h => exact Finset.le_inf' _ _ (fun r _ => H (Finset.erase_subset _ _))
  next h => exact (G_range I _ R lam hlam).2

theorem bad_antitone_of_good (I : Instance N q) (i : Fin N) (lam : ℝ) (hlam : 0 ≤ lam)
    (H : Antitone fun R' : Finset (Fin q) => G I (i.val+1) R' lam) :
    Antitone fun R' : Finset (Fin q) => Gb I i R' lam := by
  intro R R' hs
  change Gb I i R' lam ≤ Gb I i R lam
  unfold Gb badCont
  by_cases hn : (I.S i ∩ R).Nonempty
  · have hs' : I.S i ∩ R ⊆ I.S i ∩ R' :=
      fun r hr => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,hs (Finset.mem_inter.mp hr).2⟩
    have hn' := hn.mono hs'
    rw [dif_pos hn,dif_pos hn']
    apply Finset.le_inf'
    intro r hr
    refine (Finset.inf'_le _ (hs' hr)).trans (H ?_)
    exact Finset.erase_subset_erase _ hs
  · rw [dif_neg hn]
    exact badCont_le_lam I i R' lam hlam

theorem continuation_joint_mono (I : Instance N q) (i : Fin N) {g g' b b' : ℝ}
    (hg : g ≤ g') (hb : b ≤ b') (hgb : g' ≤ b') :
    g+(J I i (b-g)).toReal ≤ g'+(J I i (b'-g')).toReal := by
  have H := J_real_mono I i (sub_le_sub_right hb g)
  have L := J_real_increment I i (sub_nonneg.mpr hgb) (sub_le_sub_left hg b')
  linarith

theorem G_antitone (I : Instance N q) (i : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    Antitone fun R : Finset (Fin q) => G I i R lam := by
  intro R R' hs
  change G I i R' lam ≤ G I i R lam
  by_cases hi : i < N
  · let j : Fin N := ⟨i,hi⟩
    have H := G_antitone I (i+1) lam hlam
    have Gg := H hs
    have Gc := bad_antitone_of_good I j lam hlam H hs
    have hGoodBad := good_le_bad_of_antitone I j R lam hlam H
    rw [G.eq_def I i R' lam,G.eq_def I i R lam,dif_pos hi,dif_pos hi]
    apply min_le_min le_rfl
    exact continuation_joint_mono I j Gg Gc hGoodBad
  · rw [G.eq_def I i R' lam,G.eq_def I i R lam,dif_neg hi,dif_neg hi]
termination_by N-i
decreasing_by omega

theorem G_Gb_range (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ G I (i.val+1) R lam ∧ G I (i.val+1) R lam ≤ Gb I i R lam ∧ Gb I i R lam ≤ lam :=
  ⟨(G_range I _ R lam hlam).1,good_le_bad_of_antitone I i R lam hlam (G_antitone I _ lam hlam),
    badCont_le_lam I i R lam hlam⟩

end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem infinite_rank_children (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (h : rank I i.val R = ⊤) :
    rank I (i.val+1) R = ⊤ ∧ ∃ r ∈ I.S i ∩ R, rank I (i.val+1) (R.erase r) = ⊤ := by
  have E := gameRank_rec I.S i R
  change rank I i.val R = min (rank I (i.val+1) R) (1+db I i R) at E
  rw [h] at E
  constructor
  · exact top_le_iff.mp (E.le.trans (min_le_left _ _))
  · have H := top_le_iff.mp (E.le.trans (min_le_right _ _))
    have HB : db I i R = ⊤ := by
      rcases ENat.add_eq_top.mp H with H1 | H2
      · exact (ENat.natCast_ne_top 1 H1).elim
      · exact H2
    exact Finset.sup_eq_top_iff.mp HB

theorem G_at_infinite_rank (I : Instance N q) (i : ℕ) (R : Finset (Fin q))
    (h : rank I i R = ⊤) (lam : ℝ) (hlam : 0 ≤ lam) : G I i R lam = 0 := by
  by_cases hi : i < N
  · let j : Fin N := ⟨i,hi⟩
    obtain ⟨hg,r,hr,hb⟩ := infinite_rank_children I j R h
    have EG := G_at_infinite_rank I (i+1) R hg lam hlam
    have EB := G_at_infinite_rank I (i+1) (R.erase r) hb lam hlam
    have HB : Gb I j R lam = 0 := by
      have HB0 := (G_Gb_range I j R lam hlam).2.1
      change G I (i+1) R lam ≤ Gb I j R lam at HB0
      rw [EG] at HB0
      apply le_antisymm _ HB0
      unfold Gb badCont
      rw [dif_pos ⟨r,hr⟩]
      exact (Finset.inf'_le _ hr).trans (le_of_eq EB)
    rw [G.eq_def,dif_pos hi]
    change min lam (G I (i+1) R lam+(J I j (Gb I j R lam-G I (i+1) R lam)).toReal) = 0
    rw [EG,HB,sub_zero,J_at_zero]
    simpa using min_eq_right hlam
  · rw [G.eq_def,dif_neg hi]
termination_by N-i
decreasing_by all_goals omega

end CausalFailureRank
end

section
open Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem scaled_finset_inf {α : Type} (s : Finset α) (h : s.Nonempty)
    (f : α → ℝ → ℝ) (c : α → ℝ) (d : ℕ)
    (H : ∀ a ∈ s, Scaled (f a) d (c a)) :
    Scaled (fun t => s.inf' h (fun a => f a t)) d (s.inf' h c) := by
  unfold Scaled
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have B : ∀ a ∈ s, ∀ᶠ t : ℝ in atTop, l < f a t / iterLog d t := by
      intro a ha
      exact (tendsto_order.mp (H a ha)).1 l (hl.trans_le (Finset.inf'_le _ ha))
    filter_upwards [(eventually_all_finset s).mpr B] with t ht
    obtain ⟨a,ha,ha'⟩ := Finset.exists_mem_eq_inf' h (fun a => f a t)
    rw [ha']
    exact ht a ha
  · intro u hu
    obtain ⟨a,ha,ha'⟩ := Finset.exists_mem_eq_inf' h c
    have M := (tendsto_order.mp (H a ha)).2 u (ha'.symm.trans_lt hu)
    filter_upwards [M,iterLog_eventually_pos d] with t ht hP
    exact (div_le_div_of_nonneg_right (Finset.inf'_le _ ha) hP.le).trans_lt ht

theorem scaled_finset_less_dominates {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ℝ → ℝ) (c : α → ℝ) (r : α → ℕ) (d : ℕ)
    (h : (s.filter fun a => r a=d).Nonempty)
    (H : ∀ a ∈ s, Scaled (f a) (r a) (c a))
    (hC : ∀ a ∈ s, 0 < c a) (hr : ∀ a ∈ s, r a ≤ d) :
    Scaled (fun t => s.inf' (h.mono (Finset.filter_subset _ _)) (fun a => f a t)) d
      ((s.filter fun a => r a=d).inf' h c) := by
  let S := s.filter fun a => r a=d
  have H0 : ∀ a ∈ S, Scaled (f a) d (c a) := by
    intro a ha
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp ha
    simpa [hd] using H a hs
  have K := scaled_finset_inf S h f c d H0
  let w := Classical.choose h
  have hw : w ∈ S := Classical.choose_spec h
  have hw' : w ∈ s ∧ r w=d := Finset.mem_filter.mp hw
  have EQ : ∀ a ∈ s, ∀ᶠ t : ℝ in atTop, a ∈ S ∨ f w t < f a t := by
    intro a ha
    by_cases hA : r a=d
    · exact Filter.Eventually.of_forall fun _ => Or.inl (Finset.mem_filter.mpr ⟨ha,hA⟩)
    · have hlt : r a < d := lt_of_le_of_ne (hr a ha) hA
      have W : Scaled (f w) d (c w) := hw'.2 ▸ H w hw'.1
      exact (scaled_eventual_compare (scaled_scale_zero W hlt) (H a ha) (hC a ha)).mono
        fun t ht => Or.inr ht
  apply scaled_congr K
  filter_upwards [(eventually_all_finset s).mpr EQ] with t ht
  let hAll : s.Nonempty := h.mono (Finset.filter_subset _ _)
  change S.inf' h (fun a => f a t) = s.inf' hAll (fun a => f a t)
  apply le_antisymm
  · obtain ⟨a,ha,HE⟩ := Finset.exists_mem_eq_inf' hAll (fun a => f a t)
    calc
      _ ≤ f a t := by
        rcases ht a ha with aS | hW
        · exact Finset.inf'_le _ aS
        · exact (Finset.inf'_le _ hw).trans hW.le
      _ = _ := HE.symm
  · obtain ⟨a,ha,HE⟩ := Finset.exists_mem_eq_inf' h (fun a => f a t)
    calc
      _ ≤ f a t := Finset.inf'_le _ (Finset.mem_filter.mp ha).1
      _ = _ := HE.symm

theorem scaled_capped {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (h : 0 < d) (H : Scaled f d a) :
    Scaled (fun t => min t (f t)) d a := by
  have W := scaled_scale_zero H h
  have E := scaled_eventual_compare W scaled_identity (by norm_num : (0:ℝ) < 1)
  apply scaled_congr H
  exact E.mono (fun _ ht => (min_eq_right ht.le).symm)

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem generic_stop_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) :
    Measurable (fun tape : ℕ → α => (stopTime rule tape : ENNReal)) := by
  simp_rw [← clipped_ennreal_sup rule]
  exact Measurable.iSup fun n => clipped_nat_meas a rule n

theorem decision_some_stops {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (b : Bool) (h : decisionOf rule tape = some b) : stopTime rule tape ≠ ⊤ := by
  unfold decisionOf at h
  split at h
  next H =>
    rw [stopTime,dif_pos H]
    exact ENat.natCast_ne_top _
  next H => contradiction

theorem correct_decision_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (rule : List α → Option Bool) :
    MeasurableSet {w : Bool × (ℕ → α) | decisionOf rule w.2 = some w.1} := by
  letI : Countable (StopWords rule) := by unfold StopWords; infer_instance
  let A (ys : StopWords rule) := ({ys.winner} : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  have E : {w : Bool × (ℕ → α) | decisionOf rule w.2 = some w.1} = ⋃ ys, A ys := by
    ext w
    constructor
    · intro h
      obtain ⟨ys,hy⟩ := leaf_of_finite_stop rule w.2 (decision_some_stops rule w.2 w.1 h)
      have hd := first_stop_prefix_decision rule ys.rep w.2 ys.val.length ys.winner
        ys.rep_spec.2.1 ys.rep_spec.2.2 hy
      exact mem_iUnion.mpr ⟨ys,⟨Option.some.inj (h.symm.trans hd),hy⟩⟩
    · intro h
      obtain ⟨ys,hx,hy⟩ := mem_iUnion.mp h
      change w.1 = ys.winner at hx
      change decisionOf rule w.2 = some w.1
      rw [hx]
      exact first_stop_prefix_decision rule ys.rep w.2 ys.val.length ys.winner
        ys.rep_spec.2.1 ys.rep_spec.2.2 hy
  rw [E]
  exact MeasurableSet.iUnion fun ys => (measurableSet_singleton _).prod (prefixFiber_meas ys.rep ys.val.length)

noncomputable def localPayoff (I : Instance N q) (i : Fin N) (t : ℝ)
    (rule : List (I.α i) → Option Bool) (w : Bool × (ℕ → I.α i)) : ENNReal :=
  ENNReal.ofReal (I.c i) * (stopTime rule w.2 : ENNReal) +
    ENNReal.ofReal t * (if decisionOf rule w.2 = some w.1 then 0 else 1)

theorem localPayoff_meas (I : Instance N q) (i : Fin N) (t : ℝ) (rule : List (I.α i) → Option Bool) :
    Measurable (localPayoff I i t rule) := by
  obtain ⟨a,_⟩ := (I.P i true).support_nonempty
  have Dm : Measurable (fun w : Bool × (ℕ → I.α i) => (stopTime rule w.2 : ENNReal)) :=
    (generic_stop_meas a rule).comp measurable_snd
  have Am := correct_decision_meas rule
  unfold localPayoff
  exact (measurable_const.mul Dm).add (measurable_const.mul (measurable_const.ite Am measurable_const))

theorem J_le_deterministic (I : Instance N q) (i : Fin N) (t : ℝ) (rule : List (I.α i) → Option Bool) :
    J I i t ≤ ∫⁻ w, localPayoff I i t rule w ∂stageLaw I i := by
  unfold J
  refine (iInf_le _ (deterministicTest I i rule)).trans_eq ?_
  change (∫⁻ u : Unit × (Bool × (ℕ → I.α i)), localPayoff I i t rule u.2
    ∂(Measure.dirac ()).prod (stageLaw I i)) = _
  rw [← lintegral_map (localPayoff_meas I i t rule) measurable_snd,Measure.map_snd_prod]
  simp

end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}
theorem iid_wald_generic_clipped (I : Instance N q) (i : Fin N) (x : Bool) (rule : List (I.α i) → Option Bool) (n : ℕ) :
    (∫ tape, ∑ k ∈ Finset.range (clippedDuration rule tape n),
      logIncrement I i x (tape k) ∂iidLaw I i x) =
    (∫ tape, (clippedDuration rule tape n : ℝ) ∂iidLaw I i x) * D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let μ := iidLaw I i x
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fM : ∀ k, Measurable (F k) := sampleFlag_meas a rule
  have gM (k : ℕ) : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
  have fB (k : ℕ) (tape : ℕ → I.α i) : ‖F k tape‖ ≤ 1 := by
    unfold F sampleFlag
    split <;> norm_num
  have fI (k : ℕ) : Integrable (F k) μ := (integrable_const (1 : ℝ)).mono'
    (fM k).aestronglyMeasurable (Eventually.of_forall fun tape => by simpa using fB k tape)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    apply (integrable_const (maxIncrement I i)).mono' ((fM k).mul (gM k)).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    exact (mul_le_mul_of_nonneg_right (fB k tape) (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  have E1 (tape : ℕ → I.α i) :
      (∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k)) =
        ∑ k ∈ Finset.range n, F k tape * G k tape :=
    (sampleFlag_sum rule tape n (fun k => logIncrement I i x (tape k))).symm
  have E2 (tape : ℕ → I.α i) : (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, F k tape := by
    have H := (sampleFlag_sum rule tape n (fun _ => 1)).symm
    simpa [F] using H
  change (∫ tape, ∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k) ∂μ) =
    (∫ tape, (clippedDuration rule tape n : ℝ) ∂μ) * D I i x
  simp_rw [E1,E2]
  rw [integral_finset_sum _ (fun k _ => fgI k),integral_finset_sum _ (fun k _ => fI k),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have H := sampleFlag_indep a rule (logIncrement I i x) k μ (iid_coordinates_indep I i x)
  rw [H.integral_fun_mul_eq_mul_integral (fM k).aestronglyMeasurable (gM k).aestronglyMeasurable]
  rw [iid_increment_mean]

end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def paidTimeNat {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) : ℕ :=
  (stopTime rule tape).toNat

theorem paidTime_real_eq {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    (paidTimeNat rule tape : ℝ) = ((stopTime rule tape : ENNReal)).toReal := by
  unfold paidTimeNat
  cases stopTime rule tape using ENat.recTopCoe <;> simp [ENat.toENNReal_coe]

theorem clipped_le_paidTime {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (h : stopTime rule tape ≠ ⊤) (n : ℕ) :
    clippedDuration rule tape n ≤ paidTimeNat rule tape := by
  have E := (clipped_eq_min rule tape n).le.trans (min_le_left _ _)
  rw [← ENat.natCast_toNat h] at E
  exact_mod_cast E

theorem clipped_eq_paidTime {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (h : stopTime rule tape ≠ ⊤) {n : ℕ} (hn : paidTimeNat rule tape ≤ n) :
    clippedDuration rule tape n = paidTimeNat rule tape := by
  have E := clipped_eq_min rule tape n
  nth_rw 1 [← ENat.natCast_toNat h] at E
  rw [min_eq_left (by exact_mod_cast hn)] at E
  exact_mod_cast E

theorem finite_time_ae (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool)
    (h : (∫⁻ tape, (stopTime rule tape : ENNReal) ∂iidLaw I i x) ≠ ⊤) :
    ∀ᵐ tape ∂iidLaw I i x, stopTime rule tape ≠ ⊤ := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  have H := measure_eq_top_of_lintegral_ne_top (generic_stop_meas a rule).aemeasurable h
  have he : iidLaw I i x {tape | stopTime rule tape = ⊤} = 0 := by
    simpa only [ENat.toENNReal_eq_top] using H
  exact ae_iff.mpr (by simpa using he)

theorem paidTimeNat_of_stop {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (n : ℕ) (x : Bool) (hs : FirstStopWitness rule tape n x) : paidTimeNat rule tape = n := by
  have H : ∃ k, (rule (tapePrefix tape k)).isSome := ⟨n,by simp [hs.1]⟩
  unfold paidTimeNat
  rw [stopTime,dif_pos H,ENat.toNat_natCast]
  refine le_antisymm (Nat.find_min' H (by simp [hs.1])) ?_
  by_contra ht
  have HB := Nat.find_spec H
  rw [hs.2 _ (Nat.lt_of_not_ge ht)] at HB
  simp at HB

theorem generic_wald_details (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool)
    (h : (∫⁻ tape, (stopTime rule tape : ENNReal) ∂iidLaw I i x) ≠ ⊤) :
    Integrable (fun tape => ∑ j ∈ Finset.range (paidTimeNat rule tape), logIncrement I i x (tape j))
      (iidLaw I i x) ∧
    (∫ tape, ∑ j ∈ Finset.range (paidTimeNat rule tape), logIncrement I i x (tape j) ∂iidLaw I i x) =
      (∫ tape, (paidTimeNat rule tape : ℝ) ∂iidLaw I i x)*D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let μ := iidLaw I i x
  let X (tape : ℕ → I.α i) := paidTimeNat rule tape
  let G (j : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape j)
  let T (n : ℕ) (tape : ℕ → I.α i) := (clippedDuration rule tape n : ℝ)
  let F (n : ℕ) (tape : ℕ → I.α i) := ∑ j ∈ Finset.range (clippedDuration rule tape n), G j tape
  let X' (tape : ℕ → I.α i) := ∑ j ∈ Finset.range (X tape), G j tape
  let M := maxIncrement I i
  have hM : 0 ≤ M := maxIncrement_nonneg I i
  have hInt : Integrable (fun tape => (X tape : ℝ)) μ := by
    simp_rw [X,paidTime_real_eq]
    exact integrable_toReal_of_lintegral_ne_top (generic_stop_meas a rule).aemeasurable h
  have ha := finite_time_ae I i x rule h
  have TM (n : ℕ) : Measurable (T n) := clipped_real_meas a rule n
  have FM (n : ℕ) : Measurable (F n) := by
    unfold F
    simp_rw [← sampleFlag_sum rule _ n]
    apply Finset.measurable_fun_sum
    intro j _
    exact (sampleFlag_meas a rule j).mul ((measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply j))
  have AET (n : ℕ) : ∀ᵐ tape ∂μ, ‖T n tape‖ ≤ (X tape : ℝ) := by
    filter_upwards [ha] with tape ht
    rw [show ‖T n tape‖ = T n tape from Real.norm_of_nonneg (Nat.cast_nonneg _)]
    change (clippedDuration rule tape n : ℝ) ≤ (paidTimeNat rule tape : ℝ)
    exact_mod_cast clipped_le_paidTime rule tape ht n
  have AEF (n : ℕ) : ∀ᵐ tape ∂μ, ‖F n tape‖ ≤ (X tape : ℝ)*M := by
    filter_upwards [ha] with tape ht
    calc
      _ ≤ ∑ j ∈ Finset.range (clippedDuration rule tape n), ‖G j tape‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (clippedDuration rule tape n), M := by
        apply Finset.sum_le_sum
        intro j _
        rw [Real.norm_eq_abs]
        exact logIncrement_abs_le I i x _
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast clipped_le_paidTime rule tape ht n) hM
  have LLT : ∀ᵐ tape ∂μ, Tendsto (fun n => T n tape) atTop (𝓝 (X tape : ℝ)) := by
    filter_upwards [ha] with tape ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (X tape)] with n hn
    simp only [T,clipped_eq_paidTime rule tape ht hn,X]
  have LLF : ∀ᵐ tape ∂μ, Tendsto (fun n => F n tape) atTop (𝓝 (X' tape)) := by
    filter_upwards [ha] with tape ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (X tape)] with n hn
    simp only [F,clipped_eq_paidTime rule tape ht hn,X',X]
  have LT := tendsto_integral_of_dominated_convergence (fun tape => (X tape : ℝ))
    (fun n => (TM n).aestronglyMeasurable) hInt AET LLT
  have LF := tendsto_integral_of_dominated_convergence (fun tape => (X tape : ℝ)*M)
    (fun n => (FM n).aestronglyMeasurable) (hInt.mul_const M) AEF LLF
  have E : (fun n => ∫ tape, F n tape ∂μ) = (fun n => (∫ tape, T n tape ∂μ)*D I i x) :=
    funext (iid_wald_generic_clipped I i x rule)
  rw [E] at LF
  have hXF : AEStronglyMeasurable X' μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (FM n).aestronglyMeasurable) LLF
  refine ⟨(hInt.mul_const M).mono' hXF ?_,tendsto_nhds_unique LF (LT.mul_const (D I i x))⟩
  apply Eventually.of_forall
  intro tape
  calc
    ‖X' tape‖ ≤ ∑ j ∈ Finset.range (X tape), ‖G j tape‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (X tape), M := by
      apply Finset.sum_le_sum
      intro j _
      rw [Real.norm_eq_abs]
      exact logIncrement_abs_le I i x _
    _ = _ := by simp

theorem generic_wald (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool)
    (h : (∫⁻ tape, (stopTime rule tape : ENNReal) ∂iidLaw I i x) ≠ ⊤) :
    (∫ tape, ∑ j ∈ Finset.range (paidTimeNat rule tape), logIncrement I i x (tape j) ∂iidLaw I i x) =
      (∫ tape, (paidTimeNat rule tape : ℝ) ∂iidLaw I i x)*D I i x :=
  (generic_wald_details I i x rule h).2

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def sprtK (I : Instance N q) (i : Fin N) : ℝ :=
  maxIncrement I i + ∑ b : Bool, |logOdds I i b []|
theorem sprtK_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ sprtK I i :=
  add_nonneg (maxIncrement_nonneg I i) (Finset.sum_nonneg fun _ _ => abs_nonneg _)


theorem A_pos (I : Instance N q) (i : Fin N) : 0 < A I i := by
  unfold A
  exact mul_pos (I.c_pos i) (add_pos (div_pos (I.prior_pos i) (KL_positive I i true))
    (div_pos (sub_pos.mpr (I.prior_lt_one i)) (KL_positive I i false)))

theorem stage_time_bound (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    (∫⁻ w, ENNReal.ofReal (I.c i) * (stopTime (sprtRule I i p) w.2 : ENNReal) ∂stageLaw I i) ≤
      ENNReal.ofReal (A I i * (Real.log (1/p) + sprtK I i)) := by
  let G (tape : ℕ → I.α i) := ENNReal.ofReal (I.c i) * (stopTime (sprtRule I i p) tape : ENNReal)
  have Gm : Measurable G := measurable_const.mul (sprt_stop_meas I i p)
  let L := Real.log (1/p) + sprtK I i
  have hL : 0 ≤ L := by
    have H := Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa using hP))
    exact add_nonneg H (sprtK_nonneg I i)
  have pair (x : Bool) :
      (∫⁻ w : Bool × (ℕ → I.α i), G w.2 ∂(Measure.dirac x).prod (iidLaw I i x))
      ≤ ENNReal.ofReal (I.c i / D I i x * L) := by
    rw [← lintegral_map Gm measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
    unfold G
    rw [lintegral_const_mul _ (sprt_stop_meas I i p)]
    refine (mul_le_mul_right (iid_stop_expectation I i x p hp hP) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (I.c_pos i).le]
    congr 1
    change I.c i * (L / D I i x) = _
    ring
  change (∫⁻ w, G w.2 ∂stageLaw I i) ≤ _
  rw [stageLaw,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure]
  simp only [smul_eq_mul]
  refine (add_le_add (mul_le_mul_right (pair true) _) (mul_le_mul_right (pair false) _)).trans_eq ?_
  have hC (x : Bool) : 0 ≤ I.c i / D I i x * L := mul_nonneg (div_nonneg (I.c_pos i).le (KL_positive I i x).le) hL
  have hP' : 0 ≤ 1 - I.prior i := sub_nonneg.mpr (I.prior_lt_one i).le
  rw [← ENNReal.ofReal_mul (I.prior_pos i).le,← ENNReal.ofReal_mul hP',
    ← ENNReal.ofReal_add (mul_nonneg (I.prior_pos i).le (hC true)) (mul_nonneg hP' (hC false))]
  congr 1
  unfold A
  change I.prior i * (I.c i / D I i true * L) + (1-I.prior i)*(I.c i/D I i false*L) =
    I.c i*(I.prior i/D I i true+(1-I.prior i)/D I i false)*L
  ring

theorem J_le_sprt (I : Instance N q) (i : Fin N) (t p : ℝ) (ht : 0 ≤ t) (hp : 0 < p) (hP : p ≤ 1) :
    J I i t ≤ ENNReal.ofReal (A I i * (Real.log (1/p)+sprtK I i) + t*p) := by
  let rule := sprtRule I i p
  let S : Set (Bool × (ℕ → I.α i)) := {w | decisionOf rule w.2 ≠ some w.1}
  have SM : MeasurableSet S := (correct_decision_meas rule).compl
  have hM : Measurable (fun w : Bool × (ℕ → I.α i) =>
      ENNReal.ofReal (I.c i) * (stopTime rule w.2 : ENNReal)) :=
    measurable_const.mul ((sprt_stop_meas I i p).comp measurable_snd)
  refine (J_le_deterministic I i t rule).trans ?_
  have E (w : Bool × (ℕ → I.α i)) :
      ENNReal.ofReal t * (if decisionOf rule w.2 = some w.1 then 0 else 1) =
        S.indicator (fun _ => ENNReal.ofReal t) w := by simp [S, Set.indicator]
  simp_rw [localPayoff,E]
  rw [lintegral_add_left hM,lintegral_indicator_const SM]
  refine (add_le_add (stage_time_bound I i p hp hP) (mul_le_mul_right (sprt_bayes_error I i p hp hP) _)).trans_eq ?_
  have H : 0 ≤ Real.log (1/p)+sprtK I i := by
    have P := Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa using hP))
    exact add_nonneg P (sprtK_nonneg I i)
  rw [← ENNReal.ofReal_mul ht,
    ← ENNReal.ofReal_add (mul_nonneg (A_pos I i).le H) (mul_nonneg ht hp.le)]

theorem J_large_upper (I : Instance N q) (i : Fin N) (t : ℝ) (ht : 1 ≤ t) :
    J I i t ≤ ENNReal.ofReal (A I i * (Real.log t + sprtK I i)+1) := by
  have h : 0 < t := by linarith
  have H := J_le_sprt I i t (1/t) h.le (one_div_pos.mpr h) ((div_le_iff₀ h).2 (by simpa))
  simpa [one_div, inv_inv, mul_inv_cancel₀ h.ne'] using H

theorem J_logarithmic_upper (I : Instance N q) (i : Fin N) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → J I i t ≤ ENNReal.ofReal (K*Real.log (1+t)) := by
  let A' := A I i
  let K' := sprtK I i
  let B := A'*K'+1
  let K := 2 + A' + B/Real.log 2
  have hA : 0 < A' := A_pos I i
  have hK : 0 ≤ K' := sprtK_nonneg I i
  have hB : 0 ≤ B := by unfold B; positivity
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 ≤ B/Real.log 2 := div_nonneg hB l2.le
  refine ⟨K,fun t ht => ?_⟩
  have l1 : 0 ≤ Real.log (1+t) := Real.log_nonneg (by linarith)
  by_cases h : 1 ≤ t
  · refine (J_large_upper I i t h).trans (ENNReal.ofReal_le_ofReal ?_)
    have M := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith : 0 < t) (by linarith : t ≤ 1+t)) hA.le
    have D := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 1+t)) hr
    rw [div_mul_cancel₀ _ l2.ne'] at D
    change A'*(Real.log t+K')+1 ≤ K*Real.log (1+t)
    unfold K B at *
    nlinarith
  · refine (J_le_penalty I i t).trans (ENNReal.ofReal_le_ofReal ?_)
    have M := Real.le_log_one_add_of_nonneg ht
    have V : t ≤ 2*(2*t/(t+2)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
      nlinarith
    have H : 2 ≤ K := by unfold K; linarith
    exact (V.trans (mul_le_mul_of_nonneg_left M (by norm_num))).trans (mul_le_mul_of_nonneg_right H l1)

end CausalFailureRank
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem weighted_log_variational {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (g : ℝ) :
    p*g + p - q*Real.exp g ≤ p*Real.log (p/q) := by
  have E := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq (Real.exp_pos g)) hp)
  rw [Real.log_div (mul_pos hq (Real.exp_pos g)).ne' hp.ne',
    Real.log_mul hq.ne' (Real.exp_pos g).ne',Real.log_exp] at E
  have H := mul_le_mul_of_nonneg_left E hp.le
  rw [mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne'] at H
  rw [Real.log_div hp.ne' hq.ne']
  nlinarith

theorem finite_word_variational {α : Type} [DecidableEq α] (s : Finset α)
    (p q g : α → ℝ) (hp : ∀ a ∈ s, 0 < p a) (hq : ∀ a ∈ s, 0 < q a) :
    (∑ a ∈ s,p a*g a) + (∑ a ∈ s,p a) - (∑ a ∈ s,q a*Real.exp (g a)) ≤
      ∑ a ∈ s,p a*Real.log (p a/q a) := by
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib] using
    Finset.sum_le_sum (s := s) (fun a ha => weighted_log_variational (hp a ha) (hq a ha) (g a))

theorem risk_multiplier_absorbed {A m t : ℝ} (hA : 0 ≤ A) (hm : 0 < m)
    (ht : max 1 (2*A/m) ≤ t) :
    let C := max 1 (2*A/m)
    let z := Real.log (t/C)
    0 ≤ z ∧ A*(z+Real.exp z)/m ≤ t := by
  intro C z
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have Ct : 0 < t := hC.trans_le ht
  have H : 1 ≤ t/C := (le_div_iff₀ hC).2 (by simpa)
  have L : 0 ≤ z := Real.log_nonneg H
  have E : Real.exp z = t/C := Real.exp_log (div_pos Ct hC)
  have O : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have B : (2*A/m) ≤ C := le_max_right _ _
  refine ⟨L,?_⟩
  have K : (2*A/m)*(t/C) ≤ C*(t/C) := mul_le_mul_of_nonneg_right B (div_nonneg Ct.le hC.le)
  have KK : C*(t/C) = t := by field_simp
  rw [KK] at K
  calc
    _ ≤ A*(2*Real.exp z)/m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) hm.le
    _ = (2*A/m)*(t/C) := by rw [E]; ring
    _ ≤ t := K

theorem J_limit_of_uniform_lower (I : Instance N q) (i : Fin N) (C : ℝ) (hC : 0 < C)
    (hL : ∀ t : ℝ, max 1 C ≤ t →
      ENNReal.ofReal (A I i * Real.log (t/C)) ≤ J I i t) :
    Tendsto (fun t => (J I i t).toReal / (A I i * Real.log t)) atTop (𝓝 1) := by
  let a := A I i
  have ha : 0 < a := A_pos I i
  let l (t : ℝ) := 1 - Real.log C * (Real.log t)⁻¹
  let u (t : ℝ) := 1 + (sprtK I i + a⁻¹) * (Real.log t)⁻¹
  have V : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have L : Tendsto l atTop (𝓝 1) := by simpa [l] using tendsto_const_nhds.sub (V.const_mul (Real.log C))
  have U : Tendsto u atTop (𝓝 1) := by simpa [u] using tendsto_const_nhds.add (V.const_mul (sprtK I i+a⁻¹))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
  · filter_upwards [eventually_ge_atTop (max 2 C)] with t ht
    have H2 : 2 ≤ t := (le_max_left _ _).trans ht
    have HC : C ≤ t := (le_max_right _ _).trans ht
    have h : 0 < t := by linarith
    have dl : 0 < Real.log t := Real.log_pos (by linarith)
    apply (le_div_iff₀ (mul_pos ha dl)).mpr
    have H := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J_le_penalty I i t))
      (hL t (max_le (by linarith) HC))
    rw [ENNReal.toReal_ofReal (mul_nonneg ha.le (Real.log_nonneg ((le_div_iff₀ hC).2 (by simpa))))] at H
    rw [Real.log_div h.ne' hC.ne'] at H
    have E : l t * (a * Real.log t) = a * (Real.log t - Real.log C) := by
      unfold l
      field_simp [dl.ne']
      <;> ring
    rw [E]
    exact H
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    have h : 1 ≤ t := by linarith
    have dl : 0 < Real.log t := Real.log_pos (by linarith)
    apply (div_le_iff₀ (mul_pos ha dl)).mpr
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (J_large_upper I i t h)
    rw [ENNReal.toReal_ofReal (by have K := sprtK_nonneg I i; positivity)] at H
    have E : u t * (a * Real.log t) = a * (Real.log t + sprtK I i)+1 := by
      unfold u
      field_simp [dl.ne',ha.ne']
      <;> ring
    rw [E]
    exact H

end CausalFailureRank
end

section
open MeasureTheory Set Function Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def wordWeight (I : Instance N q) (i : Fin N) (x : Bool)
    {rule : List (I.α i) → Option Bool} (s : StopWords rule) : ℝ :=
  (iidLaw I i x (prefixFiber s.rep s.val.length)).toReal

theorem wordWeight_pos (I : Instance N q) (i : Fin N) (x : Bool)
    {rule : List (I.α i) → Option Bool} (s : StopWords rule) : 0 < wordWeight I i x s := by
  unfold wordWeight
  rw [iid_prefixFiber, ENNReal.toReal_prod]
  exact Finset.prod_pos fun _ _ => pointMass_real_pos I i x _

theorem firstStop_on_word {α : Type} {rule : List α → Option Bool} (s : StopWords rule)
    (tape : ℕ → α) (h : tape ∈ prefixFiber s.rep s.val.length) :
    FirstStopWitness rule tape s.val.length s.winner := by
  refine ⟨?_,fun j hj => ?_⟩
  · rw [show tapePrefix tape s.val.length = tapePrefix s.rep s.val.length from h]
    exact s.rep_spec.2.1
  · rw [identicalPrefix_before tape s.rep j s.val.length hj.le h]
    exact s.rep_spec.2.2 _ hj

theorem prefixLogLikelihood (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i)
    (n : ℕ) :
    (∑ j ∈ Finset.range n, logIncrement I i x (tape j)) =
      Real.log ((iidLaw I i x (prefixFiber tape n)).toReal / (iidLaw I i (!x) (prefixFiber tape n)).toReal) := by
  simp_rw [iid_prefixFiber,ENNReal.toReal_prod]
  have hp (b : Bool) (j : ℕ) : 0 < (I.P i b (tape j)).toReal := pointMass_real_pos I i b _
  rw [Real.log_div (Finset.prod_pos fun _ _ => hp x _).ne' (Finset.prod_pos fun _ _ => hp (!x) _).ne',
    Real.log_prod (fun j _ => (hp x j).ne'),Real.log_prod (fun j _ => (hp (!x) j).ne'),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact Real.log_div (hp x j).ne' (hp (!x) j).ne'

theorem wordLikelihood_on_atom (I : Instance N q) (i : Fin N) (x : Bool)
    {rule : List (I.α i) → Option Bool} (s : StopWords rule) (tape : ℕ → I.α i)
    (h : tape ∈ prefixFiber s.rep s.val.length) :
    (∑ j ∈ Finset.range (paidTimeNat rule tape), logIncrement I i x (tape j)) =
      Real.log (wordWeight I i x s / wordWeight I i (!x) s) := by
  rw [paidTimeNat_of_stop rule tape s.val.length s.winner (firstStop_on_word s tape h),
    prefixLogLikelihood]
  have E : prefixFiber tape s.val.length = prefixFiber s.rep s.val.length := by
    ext z
    unfold prefixFiber
    rw [show tapePrefix tape s.val.length = tapePrefix s.rep s.val.length from h]
  rw [E]
  rfl

theorem stopped_integral_hasSum (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool)
    (ht : (∫⁻ tape, (stopTime rule tape : ENNReal) ∂iidLaw I i x) ≠ ⊤)
    (f : (ℕ → I.α i) → ℝ) (hf : Integrable f (iidLaw I i x))
    (g : StopWords rule → ℝ)
    (hg : ∀ s tape, tape ∈ prefixFiber s.rep s.val.length → f tape = g s) :
    HasSum (fun s => wordWeight I i x s*g s) (∫ tape, f tape ∂iidLaw I i x) := by
  letI : Countable (StopWords rule) := by unfold StopWords; infer_instance
  let μ := iidLaw I i x
  let C (s : StopWords rule) := prefixFiber s.rep s.val.length
  have CM (s : StopWords rule) : MeasurableSet (C s) := prefixFiber_meas s.rep s.val.length
  have HD : Pairwise (Disjoint on C) := words_fiber_pairwise rule
  have AE : ∀ᵐ tape ∂μ, tape ∈ ⋃ s, C s := by
    filter_upwards [finite_time_ae I i x rule ht] with tape h
    exact mem_iUnion.mpr (leaf_of_finite_stop rule tape h)
  have EU : (∫ tape in ⋃ s, C s, f tape ∂μ) = ∫ tape, f tape ∂μ := by
    have AE' : (⋃ s, C s) =ᵐ[μ] univ := ae_eq_univ.mpr AE
    rw [setIntegral_congr_set AE',setIntegral_univ]
  have E (s : StopWords rule) : (∫ tape in C s, f tape ∂μ) = wordWeight I i x s*g s := by
    rw [setIntegral_congr_fun (CM s) (hg s),setIntegral_const]
    rfl
  have H : HasSum (fun s => ∫ tape in C s, f tape ∂μ) (∫ tape in ⋃ s, C s, f tape ∂μ) :=
    hasSum_integral_iUnion CM HD hf.integrableOn
  simp_rw [E,EU] at H
  exact H

end CausalFailureRank
end

section
open MeasureTheory Set Function Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

def didDeclare {α : Type} (rule : List α → Option Bool) (x : Bool) : Set (ℕ → α) :=
  {tape | decisionOf rule tape = some x}

theorem didDeclare_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (rule : List α → Option Bool) (x : Bool) : MeasurableSet (didDeclare rule x) :=
  (correct_decision_meas rule).preimage (measurable_const.prodMk measurable_id)

noncomputable def wrongProb (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool) : ℝ :=
  (iidLaw I i x).real (didDeclare rule x)ᶜ

theorem wrongProb_nonneg (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool) : 0 ≤ wrongProb I i x rule :=
  ENNReal.toReal_nonneg

theorem stopped_binary_variational (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool) (z : ℝ) (hz : 0 ≤ z)
    (hfinite : ∀ b : Bool, (∫⁻ tape, (stopTime rule tape : ENNReal) ∂iidLaw I i b) ≠ ⊤) :
    z - z*wrongProb I i x rule - Real.exp z*wrongProb I i (!x) rule ≤
      (∫ tape, (paidTimeNat rule tape : ℝ) ∂iidLaw I i x)*D I i x := by
  let μ := iidLaw I i x
  let ν := iidLaw I i (!x)
  let S := didDeclare rule x
  have SM : MeasurableSet S := didDeclare_meas rule x
  let f (tape : ℕ → I.α i) := S.indicator (fun _ => z) tape
  let L (tape : ℕ → I.α i) := ∑ j ∈ Finset.range (paidTimeNat rule tape), logIncrement I i x (tape j)
  let g (s : StopWords rule) := if s.winner = x then z else 0
  have E (s : StopWords rule) (tape : ℕ → I.α i) (h : tape ∈ prefixFiber s.rep s.val.length) :
      f tape = g s := by
    have H := first_stop_prefix_decision rule s.rep tape s.val.length s.winner s.rep_spec.2.1 s.rep_spec.2.2 h
    simp [f,S,didDeclare,Set.indicator,g,H]
  have fI : Integrable f μ := (integrable_const z).indicator SM
  have eI : Integrable (fun tape => Real.exp (f tape)) ν := by
    apply (integrable_const (Real.exp z)).mono' (Real.measurable_exp.comp
      (measurable_const.indicator SM)).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖Real.exp (f tape)‖ ≤ Real.exp z
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    by_cases h : tape ∈ S <;> simp [f,Set.indicator,h,hz]
  have LI : Integrable L μ := (generic_wald_details I i x rule (hfinite x)).1
  have hL := stopped_integral_hasSum I i x rule (hfinite x) L LI
    (fun s => Real.log (wordWeight I i x s/wordWeight I i (!x) s))
    (fun s tape h => wordLikelihood_on_atom I i x s tape h)
  have hf := stopped_integral_hasSum I i x rule (hfinite x) f fI g E
  have h1 := stopped_integral_hasSum I i x rule (hfinite x) (fun _ => 1) (integrable_const (1:ℝ))
    (fun _ => 1) (fun _ _ _ => rfl)
  have he := stopped_integral_hasSum I i (!x) rule (hfinite (!x)) (fun tape => Real.exp (f tape)) eI
    (fun s => Real.exp (g s)) (fun s tape h => congrArg Real.exp (E s tape h))
  have hs := (hf.add h1).sub he
  simp only [mul_one] at hs
  have H := Summable.tsum_le_tsum (fun s => weighted_log_variational (wordWeight_pos I i x s)
    (wordWeight_pos I i (!x) s) (g s)) hs.summable hL.summable
  rw [hs.tsum_eq,hL.tsum_eq] at H
  have Hf : (∫ tape, f tape ∂μ) = z*(1-wrongProb I i x rule) := by
    unfold f
    rw [integral_indicator_const _ SM,smul_eq_mul]
    have E0 : wrongProb I i x rule = 1 - μ.real S := by
      change μ.real Sᶜ = _
      rw [measureReal_compl SM,probReal_univ]
    rw [E0]
    ring
  have Hs : ν.real S ≤ wrongProb I i (!x) rule := by
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro tape h
    have hh : decisionOf rule tape = some x := h
    change decisionOf rule tape ≠ some (!x)
    rw [hh]
    intro ht
    have ht' := Option.some.inj ht
    cases x <;> contradiction
  have Hex : (∫ tape, Real.exp (f tape) ∂ν) ≤ 1 + Real.exp z*wrongProb I i (!x) rule := by
    have E' : (fun tape => Real.exp (f tape)) =
        fun tape => 1 + S.indicator (fun _ => Real.exp z - 1) tape := by
      funext tape
      by_cases h : tape ∈ S <;> simp [f,Set.indicator,h]
    have hi : Integrable (S.indicator (fun _ => Real.exp z-1)) ν :=
      (integrable_const (Real.exp z-1)).indicator SM
    rw [E',integral_add (integrable_const _) hi,integral_indicator_const _ SM]
    simp only [integral_const,probReal_univ,one_smul,smul_eq_mul,one_mul]
    have Hpos : 0 ≤ Real.exp z-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz)
    apply add_le_add_right
    calc
      _ ≤ wrongProb I i (!x) rule * (Real.exp z-1) := mul_le_mul_of_nonneg_right Hs Hpos
      _ ≤ _ := by nlinarith [wrongProb_nonneg I i (!x) rule]
  change (∫ tape, f tape ∂μ) + (∫ _tape, (1:ℝ) ∂μ) - (∫ tape, Real.exp (f tape) ∂ν) ≤ (∫ tape, L tape ∂μ) at H
  rw [Hf,integral_const,probReal_univ,one_smul] at H
  have W := generic_wald I i x rule (hfinite x)
  change (∫ tape, L tape ∂μ) = _ at W
  rw [W] at H
  linarith

end CausalFailureRank
end

section
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def lowerPrior (I : Instance N q) (i : Fin N) : ℝ :=
  min (I.prior i) (1-I.prior i)

theorem lowerPrior_pos (I : Instance N q) (i : Fin N) : 0 < lowerPrior I i :=
  lt_min (I.prior_pos i) (sub_pos.mpr (I.prior_lt_one i))

theorem tradeoff_real (I : Instance N q) (i : Fin N) (e T : Bool → ℝ)
    (he : ∀ b, 0 ≤ e b) (t : ℝ)
    (ht : max 1 (2*A I i/lowerPrior I i) ≤ t) :
    let C := max 1 (2*A I i/lowerPrior I i)
    let z := Real.log (t/C)
    (∀ x, z-z*e x-Real.exp z*e (!x) ≤ T x*D I i x) →
    A I i*z ≤
      I.c i * (I.prior i * T true + (1-I.prior i)*T false) +
      t*(I.prior i*e true+(1-I.prior i)*e false) := by
  intro C z H
  let a := A I i
  let m := lowerPrior I i
  let p := I.prior i
  let c := I.c i
  let E := p*e true+(1-p)*e false
  let S := z+Real.exp z
  have ha := A_pos I i
  have hm := lowerPrior_pos I i
  have hp := I.prior_pos i
  have hp' : 0 < 1-p := sub_pos.mpr (I.prior_lt_one i)
  have hc := I.c_pos i
  have E0 : 0 ≤ E := add_nonneg (mul_nonneg hp.le (he true)) (mul_nonneg hp'.le (he false))
  obtain ⟨hz,hcoef⟩ := risk_multiplier_absorbed ha.le hm ht
  change 0 ≤ z at hz
  change a*S/m ≤ t at hcoef
  have eB (b : Bool) : e b ≤ E/m := by
    apply (le_div_iff₀ hm).mpr
    cases b
    · have h := mul_le_mul_of_nonneg_left (min_le_right p (1-p)) (he false)
      exact h.trans (by dsimp only [E]; nlinarith [mul_nonneg hp.le (he true)])
    · have h := mul_le_mul_of_nonneg_left (min_le_left p (1-p)) (he true)
      exact h.trans (by dsimp only [E]; nlinarith [mul_nonneg hp'.le (he false)])
  have TK (b : Bool) : (z-S*(E/m)) / D I i b ≤ T b := by
    apply (div_le_iff₀ (KL_positive I i b)).mpr
    have H1 := mul_le_mul_of_nonneg_left (eB b) hz
    have H2 := mul_le_mul_of_nonneg_left (eB (!b)) (Real.exp_pos z).le
    have HV := H b
    change z-z*e b-Real.exp z*e (!b) ≤ T b*D I i b at HV
    dsimp only [S]
    linarith
  have W := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (TK true) hp.le)
    (mul_le_mul_of_nonneg_left (TK false) hp'.le)) hc.le
  have W' : a*(z-S*(E/m)) ≤ c*(p*T true+(1-p)*T false) := by
    refine le_trans ?_ W
    unfold a A
    change I.c i * (p/D I i true+(1-p)/D I i false)*(z-S*(E/m)) ≤ _
    apply le_of_eq
    change I.c i * (p/D I i true+(1-p)/D I i false)*(z-S*(E/m)) =
      I.c i * (p*((z-S*(E/m))/D I i true)+(1-p)*((z-S*(E/m))/D I i false))
    ring
  have K := mul_le_mul_of_nonneg_right hcoef E0
  change a*z ≤ c*(p*T true+(1-p)*T false)+t*E
  calc
    _ = a*(z-S*(E/m))+(a*S/m)*E := by ring
    _ ≤ _ := add_le_add W' K

end CausalFailureRank
end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem history_eq_meas {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ys : List α) (n : ℕ) : MeasurableSet {tape | tapePrefix tape n = ys} := by
  by_cases h : ∃ tape, tapePrefix tape n = ys
  · obtain ⟨tape,rfl⟩ := h
    exact prefixFiber_meas tape n
  · have E : {tape | tapePrefix tape n = ys} = ∅ := by
      ext tape
      exact iff_false_intro fun H => h ⟨tape,H⟩
    rw [E]
    exact MeasurableSet.empty

theorem rule_joint_meas (I : Instance N q) (i : Fin N) (τ : LocalTest I i) (n : ℕ) (b : Option Bool) :
    MeasurableSet {u : τ.Ω × (ℕ → I.α i) | τ.rule u.1 (tapePrefix u.2 n) = b} := by
  let S (w : List (I.α i)) : Set (τ.Ω × (ℕ → I.α i)) :=
    {s | τ.rule s w = b} ×ˢ {tape | tapePrefix tape n = w}
  have E : {u : τ.Ω × (ℕ → I.α i) | τ.rule u.1 (tapePrefix u.2 n) = b} = ⋃ w, S w := by
    ext u
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨_,h,rfl⟩
    · intro h
      obtain ⟨w,hs,hw⟩ := mem_iUnion.mp h
      change τ.rule u.1 w = b at hs
      change tapePrefix u.2 n = w at hw
      show τ.rule u.1 (tapePrefix u.2 n) = b
      rw [hw]
      exact hs
  rw [E]
  exact MeasurableSet.iUnion fun w => (τ.measurable_rule w b).prod (history_eq_meas w n)

theorem sampleFlag_joint_meas (I : Instance N q) (i : Fin N) (τ : LocalTest I i) (k : ℕ) :
    Measurable (fun u : τ.Ω × (ℕ → I.α i) => sampleFlag (τ.rule u.1) u.2 k) := by
  let B : Set (τ.Ω × (ℕ → I.α i)) := ⋂ j : ℕ, ⋂ _ : j ≤ k,
    {u | τ.rule u.1 (tapePrefix u.2 j) = none}
  have E : {u : τ.Ω × (ℕ → I.α i) | ∀ j ≤ k, τ.rule u.1 (tapePrefix u.2 j) = none} = B := by
    ext u
    simp [B]
  unfold sampleFlag
  apply measurable_const.ite _ measurable_const
  rw [E]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => rule_joint_meas I i τ j none

theorem stop_joint_meas (I : Instance N q) (i : Fin N) (τ : LocalTest I i) :
    Measurable (fun u : τ.Ω × (ℕ → I.α i) => (stopTime (τ.rule u.1) u.2 : ENNReal)) := by
  simp_rw [← clipped_ennreal_sup,← ENNReal.ofReal_natCast,clipped_real_repr]
  apply Measurable.iSup
  intro n
  exact (Finset.measurable_fun_sum _ (fun j _ => sampleFlag_joint_meas I i τ j)).ennreal_ofReal

theorem decision_joint_meas (I : Instance N q) (i : Fin N) (τ : LocalTest I i) (b : Bool) :
    MeasurableSet {u : τ.Ω × (ℕ → I.α i) | decisionOf (τ.rule u.1) u.2 = some b} := by
  let A (n : ℕ) : Set (τ.Ω × (ℕ → I.α i)) :=
    {u | τ.rule u.1 (tapePrefix u.2 n) = some b} ∩
      ⋂ j : ℕ, ⋂ _ : j < n, {u | τ.rule u.1 (tapePrefix u.2 j) = none}
  have E : {u : τ.Ω × (ℕ → I.α i) | decisionOf (τ.rule u.1) u.2 = some b} = ⋃ n, A n := by
    ext u
    constructor
    · intro h
      change decisionOf (τ.rule u.1) u.2 = some b at h
      unfold decisionOf at h
      split at h
      next H =>
        apply mem_iUnion.mpr
        refine ⟨Nat.find H,h,?_⟩
        simp only [Set.mem_iInter,Set.mem_setOf_eq]
        intro j hj
        exact not_not.mp (Option.isSome_iff_ne_none.not.mp (Nat.find_min H hj))
      next hn => contradiction
    · intro h
      obtain ⟨n,h1,h2⟩ := mem_iUnion.mp h
      simp only [Set.mem_iInter,Set.mem_setOf_eq] at h2
      exact first_stop_prefix_decision (τ.rule u.1) u.2 u.2 n b h1 h2 rfl
  rw [E]
  exact MeasurableSet.iUnion fun n => (rule_joint_meas I i τ n (some b)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => rule_joint_meas I i τ j none)

theorem payoff_joint_meas (I : Instance N q) (i : Fin N) (τ : LocalTest I i) (t : ℝ) :
    Measurable (fun u : τ.Ω × (Bool × (ℕ → I.α i)) => localPayoff I i t (τ.rule u.1) u.2) := by
  let P (u : τ.Ω × (Bool × (ℕ → I.α i))) := (u.1,u.2.2)
  have PM : Measurable P := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let A : Set (τ.Ω × (Bool × (ℕ → I.α i))) :=
    {u | decisionOf (τ.rule u.1) u.2.2 = some u.2.1}
  have E : A = ⋃ b : Bool, (fun u => u.2.1) ⁻¹' {b} ∩
      P ⁻¹' {v | decisionOf (τ.rule v.1) v.2 = some b} := by
    ext u
    simp [A,P]
  have AM : MeasurableSet A := by
    rw [E]
    exact MeasurableSet.iUnion fun b =>
      (measurable_fst.comp measurable_snd (measurableSet_singleton b)).inter
        (PM (decision_joint_meas I i τ b))
  exact (measurable_const.mul ((stop_joint_meas I i τ).comp PM)).add
    (measurable_const.mul (measurable_const.ite AM measurable_const))

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def durationIntegral (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool) : ENNReal :=
  ∫⁻ tape, (stopTime rule tape : ENNReal) ∂iidLaw I i x

theorem payoff_conditioned (I : Instance N q) (i : Fin N) (x : Bool) (t : ℝ)
    (rule : List (I.α i) → Option Bool) :
    (∫⁻ tape, localPayoff I i t rule (x,tape) ∂iidLaw I i x) =
      ENNReal.ofReal (I.c i) * durationIntegral I i x rule +
      ENNReal.ofReal t*ENNReal.ofReal (wrongProb I i x rule) := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  have H := generic_stop_meas a rule
  let S := (didDeclare rule x)ᶜ
  have SM : MeasurableSet S := (didDeclare_meas rule x).compl
  have E (tape : ℕ → I.α i) :
      ENNReal.ofReal t * (if decisionOf rule tape = some x then 0 else 1) =
        S.indicator (fun _ => ENNReal.ofReal t) tape := by simp [S,didDeclare,Set.indicator]
  simp_rw [localPayoff,E]
  have HM : Measurable (fun tape : ℕ → I.α i =>
      ENNReal.ofReal (I.c i) * (stopTime rule tape : ENNReal)) := measurable_const.mul H
  rw [lintegral_add_left HM,lintegral_const_mul _ H,
    lintegral_indicator_const SM]
  unfold durationIntegral wrongProb
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem stage_integral_split (I : Instance N q) (i : Fin N)
    (F : Bool × (ℕ → I.α i) → ENNReal) (hF : Measurable F) :
    (∫⁻ w, F w ∂stageLaw I i) =
      ENNReal.ofReal (I.prior i) * (∫⁻ tape, F (true,tape) ∂iidLaw I i true) +
      ENNReal.ofReal (1-I.prior i) * (∫⁻ tape, F (false,tape) ∂iidLaw I i false) := by
  rw [stageLaw,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure]
  simp only [smul_eq_mul]
  rw [lintegral_prod F hF.aemeasurable,lintegral_prod F hF.aemeasurable]
  simp only [lintegral_dirac]

theorem finite_payoff_gives_finite_times (I : Instance N q) (i : Fin N) (t : ℝ)
    (rule : List (I.α i) → Option Bool)
    (h : (∫⁻ w, localPayoff I i t rule w ∂stageLaw I i) ≠ ⊤) :
    ∀ x : Bool, durationIntegral I i x rule ≠ ⊤ := by
  rw [stage_integral_split I i _ (localPayoff_meas I i t rule),payoff_conditioned,payoff_conditioned] at h
  have c := (ENNReal.ofReal_pos.mpr (I.c_pos i)).ne'
  have p := (ENNReal.ofReal_pos.mpr (I.prior_pos i)).ne'
  have p' := (ENNReal.ofReal_pos.mpr (sub_pos.mpr (I.prior_lt_one i))).ne'
  intro x
  cases x
  · intro hn
    simp [hn,c,p'] at h
  · intro hn
    simp [hn,c,p] at h

theorem durationIntegral_toReal (I : Instance N q) (i : Fin N) (x : Bool)
    (rule : List (I.α i) → Option Bool) (h : durationIntegral I i x rule ≠ ⊤) :
    (durationIntegral I i x rule).toReal = ∫ tape, (paidTimeNat rule tape : ℝ) ∂iidLaw I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  have HA := finite_time_ae I i x rule h
  have H : ∀ᵐ tape ∂iidLaw I i x, (stopTime rule tape : ENNReal) < ⊤ := by
    filter_upwards [HA] with tape H
    exact lt_top_iff_ne_top.mpr (fun e => H (ENat.toENNReal_eq_top.mp e))
  simp_rw [paidTime_real_eq]
  exact (integral_toReal (generic_stop_meas a rule).aemeasurable H).symm

theorem deterministic_payoff_lower (I : Instance N q) (i : Fin N) (t : ℝ)
    (rule : List (I.α i) → Option Bool)
    (ht : max 1 (2*A I i/lowerPrior I i) ≤ t) :
    ENNReal.ofReal (A I i * Real.log (t / max 1 (2*A I i/lowerPrior I i))) ≤
      ∫⁻ w, localPayoff I i t rule w ∂stageLaw I i := by
  by_cases h : (∫⁻ w, localPayoff I i t rule w ∂stageLaw I i) = ⊤
  · rw [h]; exact le_top
  have H := finite_payoff_gives_finite_times I i t rule h
  let e (x : Bool) := wrongProb I i x rule
  let T (x : Bool) := (durationIntegral I i x rule).toReal
  let C := max 1 (2*A I i/lowerPrior I i)
  let z := Real.log (t/C)
  let p := I.prior i
  let c := I.c i
  have p0 : 0 ≤ p := (I.prior_pos i).le
  have p1 : 0 ≤ 1-p := (sub_pos.mpr (I.prior_lt_one i)).le
  have c0 : 0 ≤ c := (I.c_pos i).le
  have t0 : 0 ≤ t := (zero_le_one.trans (le_max_left _ _)).trans ht
  have hz : 0 ≤ z := (risk_multiplier_absorbed (A_pos I i).le (lowerPrior_pos I i) ht).1
  have E0 (x : Bool) : 0 ≤ e x := wrongProb_nonneg I i x rule
  have T0 (x : Bool) : 0 ≤ T x := ENNReal.toReal_nonneg
  have K (x : Bool) : z-z*e x-Real.exp z*e (!x) ≤ T x*D I i x := by
    have V := stopped_binary_variational I i x rule z hz H
    simpa only [T,durationIntegral_toReal I i x rule (H x)] using V
  have Ineq := tradeoff_real I i e T E0 t ht K
  rw [stage_integral_split I i _ (localPayoff_meas I i t rule),payoff_conditioned,payoff_conditioned]
  have F (x : Bool) : ENNReal.ofReal (T x) = durationIntegral I i x rule := ENNReal.ofReal_toReal (H x)
  rw [← F true,← F false]
  change ENNReal.ofReal (A I i*z) ≤
    ENNReal.ofReal p * (ENNReal.ofReal c * ENNReal.ofReal (T true) +
      ENNReal.ofReal t * ENNReal.ofReal (e true)) +
    ENNReal.ofReal (1-p) * (ENNReal.ofReal c * ENNReal.ofReal (T false) +
      ENNReal.ofReal t * ENNReal.ofReal (e false))
  rw [← ENNReal.ofReal_mul c0,← ENNReal.ofReal_mul t0,← ENNReal.ofReal_mul c0,← ENNReal.ofReal_mul t0,
    ← ENNReal.ofReal_add (mul_nonneg c0 (T0 true)) (mul_nonneg t0 (E0 true)),
    ← ENNReal.ofReal_add (mul_nonneg c0 (T0 false)) (mul_nonneg t0 (E0 false)),
    ← ENNReal.ofReal_mul p0,← ENNReal.ofReal_mul p1,
    ← ENNReal.ofReal_add (mul_nonneg p0 (add_nonneg (mul_nonneg c0 (T0 true)) (mul_nonneg t0 (E0 true))))
      (mul_nonneg p1 (add_nonneg (mul_nonneg c0 (T0 false)) (mul_nonneg t0 (E0 false))))]
  apply ENNReal.ofReal_le_ofReal
  convert Ineq using 1
  ring

theorem J_uniform_lower (I : Instance N q) (i : Fin N) (t : ℝ)
    (ht : max 1 (2*A I i/lowerPrior I i) ≤ t) :
    ENNReal.ofReal (A I i * Real.log (t / max 1 (2*A I i/lowerPrior I i))) ≤ J I i t := by
  unfold J
  apply le_iInf
  intro τ
  let G (u : τ.Ω × (Bool × (ℕ → I.α i))) := localPayoff I i t (τ.rule u.1) u.2
  change _ ≤ ∫⁻ u, G u ∂τ.ν.prod (stageLaw I i)
  rw [lintegral_prod G (payoff_joint_meas I i τ t).aemeasurable]
  have H (s : τ.Ω) := deterministic_payoff_lower I i t (τ.rule s) ht
  refine le_trans ?_ (lintegral_mono H)
  simp

end CausalFailureRank
end

section
open MeasureTheory Filter Topology CausalFailureRank
open scoped ENNReal BigOperators
set_option autoImplicit false
variable {N q : ℕ}
theorem exact_local_logarithmic_price (I : Instance N q) (i : Fin N) :
    Tendsto (fun t => (J I i t).toReal / (A I i * Real.log t)) atTop (𝓝 1) ∧
    (∀ t : ℝ, 0 ≤ t → J I i t ≤ ENNReal.ofReal t) ∧
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → J I i t ≤ ENNReal.ofReal (K * Real.log (1 + t)) := by
  let C := max 1 (2 * A I i / lowerPrior I i)
  have hc : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have H (t : ℝ) (ht : max 1 C ≤ t) :
      ENNReal.ofReal (A I i * Real.log (t/C)) ≤ J I i t :=
    J_uniform_lower I i t ((le_max_right _ _).trans ht)
  exact ⟨J_limit_of_uniform_lower I i C hc H,fun t _ => J_le_penalty I i t,J_logarithmic_upper I i⟩
end

section
open Filter Topology MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem scaled_J_comp (I : Instance N q) (i : Fin N) {f : ℝ → ℝ} {a : ℝ} {d : ℕ}
    (H : Scaled f d a) (ha : 0 < a) :
    Scaled (fun t => (J I i (f t)).toReal) (d+1) (A I i) := by
  have E := (exact_local_logarithmic_price I i).1.comp (scaled_tends_atTop H ha)
  have L := (scaled_log H ha).const_mul (A I i)
  have W := E.mul L
  simp only [one_mul,mul_one] at W
  apply W.congr'
  have F := (scaled_tends_atTop H ha).eventually_gt_atTop 1
  filter_upwards [F,iterLog_eventually_pos (d+1)] with t hP hD
  have HN : 0 < Real.log (f t) := Real.log_pos hP
  have hA := A_pos I i
  change (J I i (f t)).toReal / (A I i * Real.log (f t)) *
    (A I i * (Real.log (f t)/iterLog (d+1) t)) = _
  field_simp [HN.ne',hA.ne']

theorem scaled_zero_of_between {f g : ℝ → ℝ} {d : ℕ} (H : Scaled g d 0)
    (h : ∀ᶠ t : ℝ in atTop, 0 ≤ f t ∧ f t ≤ g t) : Scaled f d 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaled_zero_const d) H
  · filter_upwards [h,iterLog_eventually_pos d] with t ht hd
    simpa only [zero_div] using (div_nonneg ht.1 hd.le)
  · filter_upwards [h,iterLog_eventually_pos d] with t ht hd
    exact div_le_div_of_nonneg_right ht.2 hd.le

theorem bad_cont_finite_scale (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (d : ℕ)
    (hd : db I i R = d)
    (H : ∀ r ∈ I.S i ∩ R, ∀ k : ℕ, rank I (i.val+1) (R.erase r) = k →
      0 < C I (i.val+1) (R.erase r) ∧ Scaled (G I (i.val+1) (R.erase r)) k
        (C I (i.val+1) (R.erase r))) :
    ∃ b : ℝ, 0 < b ∧ Scaled (Gb I i R) d b := by
  by_cases hn : (I.S i ∩ R).Nonempty
  · let S := I.S i ∩ R
    let rnk (r : Fin q) := (rank I (i.val+1) (R.erase r)).toNat
    let coeff (r : Fin q) := C I (i.val+1) (R.erase r)
    let value (r : Fin q) := G I (i.val+1) (R.erase r)
    have HE : S.sup (fun r => rank I (i.val+1) (R.erase r)) = (d:ℕ∞) := hd
    obtain ⟨r,hr,hrank⟩ := Finset.exists_mem_eq_sup S hn (fun r => rank I (i.val+1) (R.erase r))
    have Rb (a : Fin q) (ha : a ∈ S) : rank I (i.val+1) (R.erase a) ≤ (d:ℕ∞) :=
      (Finset.le_sup (f := fun z => rank I (i.val+1) (R.erase z)) ha).trans_eq HE
    have hc (a : Fin q) (ha : a ∈ S) : rank I (i.val+1) (R.erase a) = (rnk a:ℕ∞) := by
      exact (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (Rb a ha))).symm
    have rle (a : Fin q) (ha : a ∈ S) : rnk a ≤ d := by
      have W := Rb a ha
      rw [hc a ha] at W
      exact_mod_cast W
    have E : rnk r = d := by
      have w : (rnk r:ℕ∞) = (d:ℕ∞) := (hc r hr).symm.trans (hrank.symm.trans HE)
      exact_mod_cast w
    have SW : (S.filter fun a => rnk a=d).Nonempty :=
      ⟨r,Finset.mem_filter.mpr ⟨hr,E⟩⟩
    let b := (S.filter fun a => rnk a=d).inf' SW coeff
    refine ⟨b,?_,?_⟩
    · obtain ⟨w,hw,hb⟩ := Finset.exists_mem_eq_inf' SW coeff
      rw [show b = coeff w from hb]
      exact (H w (Finset.mem_filter.mp hw).1 _ (hc w (Finset.mem_filter.mp hw).1)).1
    · have L := scaled_finset_less_dominates S value coeff rnk d SW
        (fun a ha => (H a ha _ (hc a ha)).2) (fun a ha => (H a ha _ (hc a ha)).1) rle
      apply scaled_congr L
      exact Eventually.of_forall fun t => by unfold Gb badCont; rw [dif_pos hn]
  · have H0 : d=0 := by
      have E : I.S i ∩ R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have W : (d:ℕ∞) = 0 := by simpa [db,gameBadRank,E] using hd.symm
      exact_mod_cast W
    refine ⟨1,by norm_num,?_⟩
    subst d
    apply scaled_congr scaled_identity
    exact Eventually.of_forall fun t => by unfold Gb badCont; rw [dif_neg hn]

end CausalFailureRank
end

section
open Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem scaled_step_bad_faster (I : Instance N q) (i : Fin N) (g b : ℝ → ℝ)
    (db : ℕ) (cB : ℝ) (hB : 0 < cB) (HB : Scaled b db cB) (HG : Scaled g db 0) :
    Scaled (fun t => (J I i (b t-g t)).toReal) (db+1) (A I i) := by
  exact scaled_J_comp I i (by simpa only [sub_zero] using scaled_sub HB HG) hB

theorem scaled_step_negligible (I : Instance N q) (i : Fin N) (g b : ℝ → ℝ)
    (d : ℕ) (cB : ℝ) (hB : 0 < cB) (HB : Scaled b d cB)
    (Hg : ∀ᶠ t : ℝ in atTop, 0 ≤ g t) :
    Scaled (fun t => (J I i (b t-g t)).toReal) d 0 := by
  have K := scaled_scale_zero (scaled_J_comp I i HB hB) (show d < d+1 by omega)
  apply scaled_zero_of_between K
  filter_upwards [Hg] with t ht
  exact ⟨ENNReal.toReal_nonneg,J_real_mono I i (sub_le_self _ ht)⟩

theorem scaled_stage_finite (I : Instance N q) (i : Fin N) (g b : ℝ → ℝ) (dg db : ℕ)
    (cG cB : ℝ) (hB : 0 < cB) (HG : Scaled g dg cG) (HB : Scaled b db cB)
    (Hnon : ∀ᶠ t : ℝ in atTop, 0 ≤ g t) (hgb : db ≤ dg) :
    let d := min dg (db+1)
    Scaled (fun t => g t+(J I i (b t-g t)).toReal) d
      ((if dg=d then cG else 0)+(if db+1=d then A I i else 0)) := by
  intro d
  by_cases hh : db < dg
  · have E : d=db+1 := min_eq_right (Nat.succ_le_iff.mpr hh)
    have K := scaled_step_bad_faster I i g b db cB hB HB (scaled_scale_zero HG hh)
    have X : Scaled g (db+1) (if dg=db+1 then cG else 0) := by
      by_cases W : dg=db+1
      · simpa only [W,if_true] using HG
      · simpa only [if_neg W] using scaled_scale_zero HG (show db+1 < dg by omega)
    rw [E,if_pos rfl]
    exact scaled_add X K
  · have eq : dg=db := by omega
    subst dg
    have e : d=db := min_eq_left (by omega)
    have K := scaled_step_negligible I i g b db cB hB HB Hnon
    rw [e,if_pos rfl,if_neg (by omega : db+1 ≠ db)]
    exact scaled_add HG K

theorem scaled_stage_infinite (I : Instance N q) (i : Fin N) (g b : ℝ → ℝ) (db : ℕ)
    (cB : ℝ) (hB : 0 < cB) (HB : Scaled b db cB)
    (HG : g =ᶠ[atTop] fun _ => 0) :
    Scaled (fun t => g t+(J I i (b t-g t)).toReal) (db+1) (A I i) := by
  apply scaled_congr (scaled_J_comp I i HB hB)
  filter_upwards [HG] with t ht
  simp [ht]

end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem C_suffix_sum (I : Instance N q) (R : Finset (Fin q)) (i d : ℕ) (hn : rank I i R = d) :
    C I i R = ∑ j ∈ errSet (N:=N) (fun _ => true) i, if db I j R+1=(d:ℕ∞) then A I j else 0 := by
  let j : Fin N := ⟨i,finite_rank_is_stage I R i hn⟩
  have hn' : rank I i R ≠ ⊤ := fun ht => ENat.natCast_ne_top d (hn.symm.trans ht)
  let Z := errSet (N:=N) (fun _ => true) (i+1)
  let F (k : Fin N) := if db I k R+1 = (d:ℕ∞) then A I k else 0
  have hZ : j ∉ Z := by simp [Z,errSet_mem,j]
  have E : errSet (N:=N) (fun _ => true) i = insert j Z := by
    have H := errSet_step (fun _ => true) j
    simpa [Z,j] using H
  have U : (if rank I (i+1) R = rank I i R then C I (i+1) R else 0) = ∑ k ∈ Z,F k := by
    by_cases h : rank I (i+1) R = rank I i R
    · rw [if_pos h]
      exact C_suffix_sum I R (i+1) d (h.trans hn)
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : i+1 ≤ k.val := ((errSet_mem _ _ k).mp hk).1
      have L := (rank_stage_mono I R) hk'
      have M : (d:ℕ∞) < rank I (i+1) R := by
        rw [← hn]
        exact lt_of_le_of_ne (rank_stage_le_next I R i) (Ne.symm h)
      have V : (d:ℕ∞) < db I k R+1 := ((M.trans_le L).trans_le (rank_le_bad_add I R k))
      exact if_neg (Ne.symm V.ne)
  rw [E,Finset.sum_insert hZ,C_at_step I R j hn']
  change (if rank I (i+1) R = rank I i R then C I (i+1) R else 0) +
    (if db I j R+1=rank I i R then A I j else 0) = F j + ∑ k ∈ Z,F k
  rw [U,hn]
  exact add_comm _ _
termination_by N-i
decreasing_by have E := finite_rank_is_stage I R i hn; omega

theorem errSet_always_initial : errSet (N:=N) (fun _ => true) 0 = Finset.univ := by
  ext j
  simp [errSet]

end CausalFailureRank
end

section
open Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem finite_rank_positive_nat (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (d : ℕ)
    (H : rank I i R = d) : 0 < d := by
  have K : (0 : ℕ∞) < gameRank I.S i R := (rank_above_iff I.S i R 0).mpr (handles_zero I.S i R)
  change (0 : ℕ∞) < rank I i R at K
  rw [H] at K
  exact_mod_cast K

theorem bad_rank_finite_of_parent (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (h : rank I i.val R ≠ ⊤) : db I i R ≠ ⊤ := by
  intro B
  have H := gameBadRank_le I.S i R
  change db I i R ≤ rank I (i.val+1) R at H
  rw [B] at H
  have H' := top_le_iff.mp H
  have E := gameRank_rec I.S i R
  change rank I i.val R = min (rank I (i.val+1) R) (1+db I i R) at E
  have HT : (1 : ℕ∞)+⊤ = ⊤ := ENat.add_eq_top.mpr (Or.inr rfl)
  rw [H',B,HT,min_self] at E
  exact h E

theorem G_finite_scaled (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (d : ℕ)
    (hd : rank I i R = d) : Scaled (G I i R) d (C I i R) := by
  have hi := finite_rank_is_stage I R i hd
  let j : Fin N := ⟨i,hi⟩
  have hn : rank I i R ≠ ⊤ := fun ht => ENat.natCast_ne_top d (hd.symm.trans ht)
  let dbN := (db I j R).toNat
  have EB : db I j R = (dbN:ℕ∞) :=
    (ENat.natCast_toNat (bad_rank_finite_of_parent I j R hn)).symm
  obtain ⟨cB,hcB,HB⟩ := bad_cont_finite_scale I j R dbN EB (fun r hr k hk =>
    ⟨C_positive_of_finite I (R.erase r) (i+1) k hk,G_finite_scaled I (i+1) (R.erase r) k hk⟩)
  let g := G I (i+1) R
  let b := Gb I j R
  let cG := C I (i+1) R
  have hrp := finite_rank_positive_nat I i R d hd
  have HN : ∀ᶠ t : ℝ in atTop, 0 ≤ g t :=
    (eventually_ge_atTop (0:ℝ)).mono fun t ht => (G_range I (i+1) R t ht).1
  have ER := gameRank_rec I.S j R
  change rank I i R = min (rank I (i+1) R) (1+db I j R) at ER
  have EC := C_at_step I R j hn
  change C I i R =
    (if rank I (i+1) R = rank I i R then cG else 0) +
    (if db I j R+1 = rank I i R then A I j else 0) at EC
  have S : Scaled (fun t => g t+(J I j (b t-g t)).toReal) d (C I i R) := by
    by_cases H : rank I (i+1) R = ⊤
    · have e : d=dbN+1 := by
        rw [hd,H,EB,min_eq_right le_top] at ER
        exact_mod_cast (show (d:ℕ∞) = (dbN:ℕ∞)+1 by simpa [add_comm] using ER)
      have goodZ : g =ᶠ[atTop] fun _ => 0 :=
        (eventually_ge_atTop (0:ℝ)).mono fun t ht => G_at_infinite_rank I (i+1) R H t ht
      have W := scaled_stage_infinite I j g b dbN cB hcB HB goodZ
      have CE : C I i R = A I j := by
        rw [EC,hd,H,EB,if_neg ((ENat.natCast_ne_top d).symm),if_pos,zero_add]
        exact_mod_cast e.symm
      simpa only [e,CE] using W
    · let dgN := (rank I (i+1) R).toNat
      have EG : rank I (i+1) R = (dgN:ℕ∞) := (ENat.natCast_toNat H).symm
      have DG : dbN ≤ dgN := by
        have K := gameBadRank_le I.S j R
        change db I j R ≤ rank I (i+1) R at K
        rw [EB,EG] at K
        exact_mod_cast K
      have e : d=min dgN (dbN+1) := by
        rw [hd,EB,EG] at ER
        have Q : (d:ℕ∞) = min (dgN:ℕ∞) ((dbN:ℕ∞)+1) := by simpa [add_comm] using ER
        by_cases c : dgN ≤ dbN+1
        · rw [min_eq_left c]
          rw [min_eq_left (by exact_mod_cast c : (dgN:ℕ∞) ≤ (dbN:ℕ∞)+1)] at Q
          exact_mod_cast Q
        · have c' := (Nat.lt_of_not_ge c).le
          rw [min_eq_right c']
          rw [min_eq_right (by exact_mod_cast c' : (dbN:ℕ∞)+1 ≤ (dgN:ℕ∞))] at Q
          exact_mod_cast Q
      have HG : Scaled g dgN cG := G_finite_scaled I (i+1) R dgN EG
      have F := scaled_stage_finite I j g b dgN dbN cG cB hcB HG HB HN DG
      rw [← e] at F
      rw [EC,hd,EG,EB]
      exact_mod_cast F
  apply scaled_congr (scaled_capped hrp S)
  exact Eventually.of_forall fun t => by
    unfold g b Gb
    rw [G.eq_def,dif_pos hi]
termination_by N-i
decreasing_by all_goals omega

end CausalFailureRank
end

section
open Filter Topology MeasureTheory CausalFailureRank
open scoped ENNReal
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) :
    (rank I i R = ⊤ → ∀ lam : ℝ, 0 < lam → G I i R lam = 0) ∧
    ∀ d : ℕ, rank I i R = d →
      0 < C I i R ∧
      Tendsto (fun lam => G I i R lam / (C I i R * iterLog d lam)) atTop (𝓝 1) := by
  refine ⟨fun h t ht => G_at_infinite_rank I i R h t ht.le,fun d h => ?_⟩
  have P := C_positive_of_finite I R i d h
  refine ⟨P,?_⟩
  have H := (G_finite_scaled I i R d h).div_const (C I i R)
  rw [div_self P.ne'] at H
  simpa only [div_div,mul_comm (iterLog d _) (C I i R)] using H
end
