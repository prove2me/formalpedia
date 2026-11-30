-- Prove2me | solution 1 for MinSumFPT.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:44.152608+00:00
-- url     : https://prove2.me/submissions/88714b84-7e68-4e4d-9bb2-2b52ecd346be

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_17.hex_3e.Def_MinSumFPT_IsCovered
import Definitions.hex_0a.hex_03.Def_MinSumFPT_Delta
import Theorems.hex_50.hex_29.Thm_MinSumFPT_core_bound


namespace MinSumFPT.IsoAux
open Finset

/-- dual lower bound: for a potential `v` with `v j - v i ≤ d i j`, every flow representing `z`
costs at least `⟨v, z⟩`. -/
lemma transNorm_ge_dot {n : ℕ} (d : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i j, v j - v i ≤ d i j) (z : Fin n → ℝ)
    (hne : ∃ F : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ F i j) ∧
      z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    ∑ x, v x * z x ≤ PerturbedWF.transNorm d z := by
  unfold PerturbedWF.transNorm
  apply le_csInf
  · obtain ⟨F, hF0, hz⟩ := hne
    exact ⟨_, F, hF0, hz, rfl⟩
  · rintro c ⟨F, hF0, rfl, rfl⟩
    have key : ∑ x, v x * ((∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) :
          Fin n → ℝ) x)
        = ∑ i, ∑ j, F i j * (v j - v i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [key]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (d i j)]
    exact mul_le_mul_of_nonneg_left (hv i j) (hF0 i j)

lemma transNorm_le_flow {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (z : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (hF0 : ∀ i j, 0 ≤ F i j)
    (hz : z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    PerturbedWF.transNorm d z ≤ ∑ i, ∑ j, d i j * F i j := by
  unfold PerturbedWF.transNorm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨G, hG0, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hd0 i j) (hG0 i j)
  · exact ⟨F, hF0, hz, rfl⟩

/-- the star flow `y ↦ x` with masses `π y`. -/
lemma star_repr {n : ℕ} (x : Fin n) (π : Fin n → ℝ) (hπ1 : ∑ y, π y = 1) :
    unitVec x - π = ∑ i, ∑ j, (if j = x then π i else 0) •
      (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitVec]
  have : ∀ i, ∑ j, (if j = x then π i else 0) *
      ((Pi.single j (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t)
      = π i * ((Pi.single x (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t) := by
    intro i
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  congr 1
  simp [Pi.single_apply]

theorem transNorm_star {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x : Fin n) (π : Fin n → ℝ) (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    PerturbedWF.transNorm d (unitVec x - π) = ∑ y, π y * d x y := by
  obtain ⟨hdd, hd0, hds, hdt⟩ := hd
  have hrep := star_repr x π hπ1
  apply le_antisymm
  · refine (transNorm_le_flow d hd0 _ _ (fun i j => ?_) hrep).trans (le_of_eq ?_)
    · split_ifs <;> simp [hπ0]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [hds i x, mul_comm]
      · intro b _ hb; simp [hb]
      · simp
  · have h := transNorm_ge_dot d (fun t => - d x t) (fun i j => ?_) (unitVec x - π)
      ⟨_, fun i j => ?_, hrep⟩
    · refine le_of_eq_of_le ?_ h
      simp only [Pi.sub_apply, unitVec, mul_sub, Finset.sum_sub_distrib]
      have : ∑ t, -d x t * (Pi.single x (1:ℝ) : Fin n → ℝ) t = 0 := by
        rw [Finset.sum_eq_single x] <;> simp_all
      rw [this]
      simp [mul_comm]
    · have := hdt x i j
      have := hdt x j i
      linarith [hds i j]
    · split_ifs <;> simp [hπ0]

theorem transNorm_pair {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x y : Fin n) : PerturbedWF.transNorm d (unitVec x - unitVec y) = d x y := by
  have h := transNorm_star d hd x (unitVec y) (fun t => by
    simp only [unitVec, Pi.single_apply]; split_ifs <;> norm_num) (by simp [unitVec])
  rw [h, Finset.sum_eq_single y]
  · simp [unitVec, hd.2.2.1 x y]
  · intro b _ hb; simp [unitVec, hb]
  · simp

lemma centroid_nonneg {n : ℕ} (C : Finset (Fin n)) (y : Fin n) : 0 ≤ centroid C y := by
  unfold centroid; split_ifs <;> positivity

lemma centroid_sum {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) : ∑ y, centroid C y = 1 := by
  unfold centroid
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  field_simp

theorem transNorm_centroid {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (C : Finset (Fin n)) (hC : C.Nonempty) (x : Fin n) :
    PerturbedWF.transNorm d (unitVec x - centroid C) = (1 / (C.card : ℝ)) * ∑ y ∈ C, d x y := by
  rw [transNorm_star d hd x _ (centroid_nonneg C) (centroid_sum C hC), Finset.mul_sum]
  unfold centroid
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

end MinSumFPT.IsoAux



open scoped Classical

namespace MinSumFPT.L9Aux
open MinSumFPT

lemma approxCenter_of_core {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (Λ : ℝ) (C : Finset (Fin n)) (hC : C.Nonempty) (p : Fin n) (hp : p ∈ core d 2 C) :
    IsApproxCenter d Λ k 0 3 C p := by
  unfold IsApproxCenter
  simp only [MinSumFPT.IsoAux.transNorm_pair d hd, zero_div, zero_mul, zero_add]
  have hc : (0:ℝ) < C.card := by exact_mod_cast hC.card_pos
  unfold core at hp
  rw [Finset.mem_filter] at hp
  obtain ⟨-, hp⟩ := hp
  rw [MinSumFPT.IsoAux.transNorm_centroid d hd C hC] at hp
  have hD : Delta d C = MinSumClust.cost d C / (C.card:ℝ)^2 := by
    unfold Delta
    simp only [MinSumFPT.IsoAux.transNorm_centroid d hd C hC, ← Finset.mul_sum]
    unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
    field_simp
  rw [hD] at hp
  -- triangle: d x p ≤ (1/|C|) Σ_y (d x y + d y p)
  have htri : ∀ x, d x p ≤ (1 / (C.card:ℝ)) * ∑ y ∈ C, (d x y + d y p) := by
    intro x
    have : ∑ y ∈ C, d x p ≤ ∑ y ∈ C, (d x y + d y p) :=
      Finset.sum_le_sum fun y _ => hd.2.2.2 x y p
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    linarith
  have hsum : ∑ x ∈ C, d x p ≤ ∑ x ∈ C, (1 / (C.card:ℝ)) * ∑ y ∈ C, (d x y + d y p) :=
    Finset.sum_le_sum fun x _ => htri x
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcost : MinSumClust.cost d C = ∑ x ∈ C, ∑ y ∈ C, d x y := rfl
  have hsym : ∑ y ∈ C, d y p = ∑ y ∈ C, d p y := Finset.sum_congr rfl fun y _ => hd.2.2.1 y p
  rw [← hcost, hsym] at hsum
  -- hp : 1/|C| * Σ d p y ≤ 2 * (cost/|C|^2)
  have hp' : ∑ y ∈ C, d p y ≤ 2 * MinSumClust.cost d C / C.card := by
    have := mul_le_mul_of_nonneg_left hp hc.le
    rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have h1 : (C.card:ℝ) * ∑ y ∈ C, d p y ≤ MinSumClust.cost d C + (C.card:ℝ) * ∑ y ∈ C, d p y := by
    have := mul_le_mul_of_nonneg_left hsum hc.le
    rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
    exact this
  have h2 : (C.card:ℝ) * ∑ y ∈ C, d p y ≤ 2 * MinSumClust.cost d C := by
    have := mul_le_mul_of_nonneg_left hp' hc.le
    calc _ ≤ _ := this
      _ = _ := by field_simp
  rw [hsym]
  linarith

end MinSumFPT.L9Aux

open MinSumFPT in
theorem solution {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (hk : 0 < k) (σ : Fin n → Fin k)
    (hsort : ∀ i j : Fin k, i ≤ j → (clusterOf σ j).card ≤ (clusterOf σ i).card)
    (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (hm : 2 * (k : ℝ) * Real.log (k / δ) ≤ m) :
    (1 - δ / k) * (n : ℝ) ^ m ≤
      ((Finset.univ.filter (fun s : Fin m → Fin n =>
        IsCovered d (optCost d k) k 0 3 (Finset.univ.image s) (clusterOf σ ⟨0, hk⟩))).card : ℝ) := by
  set C1 := clusterOf σ ⟨0, hk⟩ with hC1
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  -- trivial case δ ≥ k
  by_cases hδk : (k:ℝ) ≤ δ
  · have : 1 - δ / k ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hkpos]; linarith
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg this (by positivity)) (by positivity)
  push Not at hδk
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have : Real.log (k / δ) > 0 := Real.log_pos (by rw [one_lt_div hδ]; exact hδk)
      simp at hm; nlinarith
    · simp [zero_pow hm0.ne']
  -- sizes: n ≤ k * |C1|
  have hsumcard : ∑ i : Fin k, (clusterOf σ i).card = n := by
    unfold clusterOf
    rw [← Finset.card_biUnion]
    · convert Finset.card_univ (α := Fin n) using 2
      · ext x; simp
      · simp
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact hij (h1 ▸ h2)
  have hnk : (n:ℝ) ≤ k * C1.card := by
    have : ∑ i : Fin k, (clusterOf σ i).card ≤ ∑ _i : Fin k, C1.card :=
      Finset.sum_le_sum fun i _ => hsort ⟨0, hk⟩ i (by simp [Fin.le_def])
    rw [hsumcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hC1ne : C1.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h
    push Not at h
    have : C1.card = 0 := by omega
    rw [this] at hnk
    have : (n:ℝ) ≤ 0 := by simpa using hnk
    have : (0:ℝ) < n := by exact_mod_cast hn
    linarith
  set K := core d 2 C1 with hK
  have hKcard : (1 - (2:ℝ)⁻¹) * C1.card < K.card := MinSumFPT.core_bound d hd 2 (by norm_num) C1 hC1ne
  have hKn : (n:ℝ) / (2 * k) ≤ K.card := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- covered tuples ⊇ tuples hitting K
  have hsub : Finset.univ.filter (fun s : Fin m → Fin n => ∃ t, s t ∈ K) ⊆
      Finset.univ.filter (fun s : Fin m → Fin n =>
        IsCovered d (optCost d k) k 0 3 (Finset.univ.image s) C1) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    obtain ⟨t, ht⟩ := hs
    exact ⟨s t, Finset.mem_image_of_mem s (Finset.mem_univ t),
      MinSumFPT.L9Aux.approxCenter_of_core d hd _ C1 hC1ne (s t) ht⟩
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
  -- count tuples hitting K: n^m - (n-|K|)^m
  have hmiss : (Finset.univ.filter (fun s : Fin m → Fin n => ¬ ∃ t, s t ∈ K)).card
      = (Finset.univ.filter (fun x : Fin n => x ∉ K)).card ^ m := by
    have : Finset.univ.filter (fun s : Fin m → Fin n => ¬ ∃ t, s t ∈ K) =
        Fintype.piFinset (fun _ => Finset.univ.filter (fun x : Fin n => x ∉ K)) := by
      ext s; simp
    rw [this, Fintype.card_piFinset]; simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → Fin n))) (fun s => ∃ t, s t ∈ K)
  rw [hmiss, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsplit
  have hcompl : (Finset.univ.filter (fun x : Fin n => x ∉ K)).card = n - K.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]; simp
  rw [hcompl] at hsplit
  have hKle : K.card ≤ n := by
    calc K.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hcast : ((Finset.univ.filter (fun s : Fin m → Fin n => ∃ t, s t ∈ K)).card : ℝ)
      = (n:ℝ)^m - ((n:ℝ) - K.card)^m := by
    have := congrArg (fun z : ℕ => (z:ℝ)) hsplit
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hKle] at this
    linarith
  rw [hcast]
  -- (n - |K|)^m ≤ (δ/k) n^m
  have hratio : (n:ℝ) - K.card ≤ n * (1 - 1 / (2 * k)) := by
    have : (n:ℝ) * (1 / (2*k)) = n / (2*k) := by ring
    nlinarith
  have hbase0 : 0 ≤ (n:ℝ) - K.card := by
    have : (K.card:ℝ) ≤ n := by exact_mod_cast hKle
    linarith
  have hq0 : 0 ≤ 1 - 1 / (2 * (k:ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpow : ((n:ℝ) - K.card)^m ≤ (n:ℝ)^m * (1 - 1 / (2 * k))^m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbase0 hratio m
  have hexp : (1 - 1 / (2 * (k:ℝ)))^m ≤ δ / k := by
    have h1 : 1 - 1 / (2 * (k:ℝ)) ≤ Real.exp (-(1 / (2 * k))) := by
      have := Real.add_one_le_exp (-(1 / (2 * (k:ℝ)))); linarith
    calc (1 - 1 / (2 * (k:ℝ)))^m ≤ (Real.exp (-(1 / (2 * k))))^m :=
          pow_le_pow_left₀ hq0 h1 m
      _ = Real.exp (-(m / (2 * k))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (k / δ)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
      _ = δ / k := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have : ((n:ℝ) - K.card)^m ≤ (n:ℝ)^m * (δ / k) :=
    hpow.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  nlinarith

