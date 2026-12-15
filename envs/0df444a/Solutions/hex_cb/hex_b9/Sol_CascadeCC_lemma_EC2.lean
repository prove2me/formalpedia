-- Prove2me | solution 1 for CascadeCC.lemma_EC2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:46:52.297355+00:00
-- url     : https://prove2.me/submissions/4f8672ce-9ea2-478c-b2b1-d718b58af845

import Mathlib
import Definitions.hex_d2.hex_a3.Def_CascadeCC_Analysis

open CascadeCC

namespace CascadeCCAux2

variable {J : ℕ}

lemma arrival_zero (M : Instance J) (a : Fin J → ℝ) (h : 0 < J) :
    arrival M a ⟨0, h⟩ = M.lam := by
  unfold arrival
  have : (Finset.univ.filter (fun i : Fin J => i < ⟨0, h⟩)) = ∅ := by
    ext i; simp [Fin.lt_def]
  rw [this]; simp

lemma arrival_succ (M : Instance J) (a : Fin J → ℝ) (j : ℕ) (h : j + 1 < J) :
    arrival M a ⟨j + 1, h⟩ =
      arrival M a ⟨j, by omega⟩ * ((1 - a ⟨j, by omega⟩) * M.zeta ⟨j, by omega⟩) := by
  unfold arrival
  have : (Finset.univ.filter (fun i : Fin J => i < ⟨j + 1, h⟩)) =
      insert (⟨j, by omega⟩ : Fin J) (Finset.univ.filter (fun i : Fin J => i < ⟨j, by omega⟩)) := by
    ext i; simp [Fin.lt_def, Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp)]
  ring

lemma hatArrival_succ (M : Instance J) (v : Fin J → ℝ) (j : ℕ) (h : j < J) :
    hatArrival M v (j + 1) = M.zeta ⟨j, h⟩ * (hatArrival M v j - v ⟨j, h⟩) := by
  rw [hatArrival]; simp [h]

lemma arrival_hatRate (M : Instance J) (a δ : Fin J → ℝ)
    (hdef : ∀ j : Fin J, hatArrival M (hatPurchase M a δ) j ≠ 0) :
    ∀ (j : ℕ) (h : j < J), arrival M (hatRate M a δ) ⟨j, h⟩ = hatArrival M (hatPurchase M a δ) j := by
  intro j
  induction j with
  | zero => intro h; rw [arrival_zero]; rfl
  | succ j ih =>
    intro h
    have hj : j < J := by omega
    rw [arrival_succ, ih hj, hatArrival_succ M _ j hj]
    have h0 := hdef ⟨j, hj⟩
    simp only at h0
    unfold hatRate
    simp only
    field_simp

lemma purchase_hatRate (M : Instance J) (a δ : Fin J → ℝ)
    (hdef : ∀ j : Fin J, hatArrival M (hatPurchase M a δ) j ≠ 0) (j : Fin J) :
    purchase M (hatRate M a δ) j = purchase M a j - δ j := by
  unfold purchase
  have := arrival_hatRate M a δ hdef j.1 j.2
  simp only [Fin.eta] at this
  rw [this]
  have h0 := hdef j
  unfold hatRate
  rw [mul_div_cancel₀ _ h0]
  rfl

lemma qRow_zero (M : Instance J) (h : 0 < J) : qRow M ⟨0, h⟩ = 0 := by
  unfold qRow
  have : (Finset.univ.filter (fun i : Fin J => i < ⟨0, h⟩)) = ∅ := by
    ext i; simp [Fin.lt_def]
  rw [this]; simp

lemma qRow_succ (M : Instance J) (j : ℕ) (h : j + 1 < J) :
    qRow M ⟨j + 1, h⟩ = M.zeta ⟨j, by omega⟩ * (qRow M ⟨j, by omega⟩ + 1) := by
  unfold qRow
  have e : (Finset.univ.filter (fun i : Fin J => i < ⟨j + 1, h⟩)) =
      insert (⟨j, by omega⟩ : Fin J) (Finset.univ.filter (fun i : Fin J => i < ⟨j, by omega⟩)) := by
    ext i; simp [Fin.lt_def, Fin.ext_iff]; omega
  rw [e, Finset.sum_insert (by simp)]
  have e1 : (Finset.univ.filter (fun m : Fin J => (⟨j, by omega⟩ : Fin J) ≤ m ∧ m < ⟨j + 1, h⟩)) =
      {(⟨j, by omega⟩ : Fin J)} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val, Fin.ext_iff]; omega
  rw [e1, Finset.prod_singleton, mul_add, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i.1 < j := by simpa [Fin.lt_def] using hi
  have e2 : (Finset.univ.filter (fun m : Fin J => i ≤ m ∧ m < ⟨j + 1, h⟩)) =
      insert (⟨j, by omega⟩ : Fin J)
        (Finset.univ.filter (fun m : Fin J => i ≤ m ∧ m < ⟨j, by omega⟩)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val, Fin.ext_iff]; omega
  rw [e2, Finset.prod_insert (by simp)]

lemma qRow_nonneg (M : Instance J) : ∀ (j : ℕ) (h : j < J), 0 ≤ qRow M ⟨j, h⟩ := by
  intro j
  induction j with
  | zero => intro h; rw [qRow_zero]
  | succ j ih =>
    intro h
    rw [qRow_succ]
    exact mul_nonneg (M.zeta_mem _).1.le (by linarith [ih (by omega)])

lemma qRow_le_Q (M : Instance J) (j : Fin J) : qRow M j ≤ Q M :=
  le_ciSup (f := qRow M) (Finite.bddAbove_range (qRow M)) j

lemma Q_nonneg (M : Instance J) (j : Fin J) : 0 ≤ Q M :=
  le_trans (qRow_nonneg M j.1 j.2) (qRow_le_Q M j)

lemma dev_bound (M : Instance J) (a δ : Fin J → ℝ) (B : ℝ) (hB : ∀ j, |δ j| ≤ B) :
    ∀ (j : ℕ) (h : j < J),
      |hatArrival M (hatPurchase M a δ) j - arrival M a ⟨j, h⟩| ≤ B * qRow M ⟨j, h⟩ := by
  intro j
  induction j with
  | zero => intro h; rw [arrival_zero, qRow_zero]; simp [hatArrival]
  | succ j ih =>
    intro h
    have hj : j < J := by omega
    have ih' := ih hj
    rw [hatArrival_succ M _ j hj, arrival_succ, qRow_succ]
    have hz := (M.zeta_mem ⟨j, hj⟩).1
    have e : M.zeta ⟨j, hj⟩ * (hatArrival M (hatPurchase M a δ) j - hatPurchase M a δ ⟨j, hj⟩) -
        arrival M a ⟨j, hj⟩ * ((1 - a ⟨j, hj⟩) * M.zeta ⟨j, hj⟩) =
        M.zeta ⟨j, hj⟩ * ((hatArrival M (hatPurchase M a δ) j - arrival M a ⟨j, hj⟩) + δ ⟨j, hj⟩) := by
      unfold hatPurchase purchase; ring
    rw [e, abs_mul, abs_of_pos hz]
    have := abs_add_le (hatArrival M (hatPurchase M a δ) j - arrival M a ⟨j, hj⟩) (δ ⟨j, hj⟩)
    have := hB ⟨j, hj⟩
    have : |hatArrival M (hatPurchase M a δ) j - arrival M a ⟨j, hj⟩ + δ ⟨j, hj⟩| ≤
        B * (qRow M ⟨j, hj⟩ + 1) := by linarith
    calc M.zeta ⟨j, hj⟩ * |hatArrival M (hatPurchase M a δ) j - arrival M a ⟨j, hj⟩ + δ ⟨j, hj⟩|
        ≤ M.zeta ⟨j, hj⟩ * (B * (qRow M ⟨j, hj⟩ + 1)) := mul_le_mul_of_nonneg_left this hz.le
      _ = B * (M.zeta ⟨j, hj⟩ * (qRow M ⟨j, hj⟩ + 1)) := by ring

/-- Part A: the ideal rates stay in (0, u) and the corrected purchase rate is positive. -/
lemma partA (M : Instance J) (a : Fin J → ℝ) (hau : ∀ j, a j ∈ Set.Ioo 0 M.u) (φ : ℝ)
    (hφ : IsAdmissible M a φ) (δ : Fin J → ℝ) (hδ : ‖δ‖ < φ / 2) (j : Fin J) :
    hatRate M a δ j ∈ Set.Ioo 0 M.u ∧ δ j < purchase M a j := by
  obtain ⟨hφ0, h1, h2, h3⟩ := hφ
  set B := ‖δ‖ with hBdef
  have hB0 : 0 ≤ B := norm_nonneg _
  have hB : ∀ i, |δ i| ≤ B := fun i => by
    have := norm_le_pi_norm δ i; rwa [Real.norm_eq_abs] at this
  have hQ := Q_nonneg M j
  have hd := dev_bound M a δ B hB j.1 j.2
  simp only [Fin.eta] at hd
  have hq := qRow_le_Q M j
  have hq0 := qRow_nonneg M j.1 j.2
  simp only [Fin.eta] at hq0
  set D := hatArrival M (hatPurchase M a δ) j - arrival M a j with hD
  have hDle : |D| ≤ B * Q M := le_trans hd (mul_le_mul_of_nonneg_left hq hB0)
  have hσ : 0 < arrival M a j := by
    have := h1 j
    unfold purchase at this
    have hpos : 0 < arrival M a j * a j := by linarith
    exact (pos_iff_pos_of_mul_pos hpos).2 (hau j).1
  have hBQ : B * Q M ≤ φ / 2 * Q M := mul_le_mul_of_nonneg_right hδ.le hQ
  have hDabs := abs_le.1 hDle
  have hδabs := abs_le.1 (hB j)
  have hhat : hatArrival M (hatPurchase M a δ) j = arrival M a j + D := by rw [hD]; ring
  have hσhat : 0 < hatArrival M (hatPurchase M a δ) j := by
    rw [hhat]; have := h2 j; linarith
  have hv : δ j < purchase M a j := by have := h1 j; linarith
  have hvhat : 0 < hatPurchase M a δ j := by unfold hatPurchase; linarith
  refine ⟨⟨?_, ?_⟩, hv⟩
  · unfold hatRate; exact div_pos hvhat hσhat
  · unfold hatRate
    rw [div_lt_iff₀ hσhat, hhat]
    unfold hatPurchase purchase
    have hu := M.u_mem
    have h3j := h3 j
    have : M.u * (B * Q M) ≤ B * Q M := by
      have : 0 ≤ B * Q M := mul_nonneg hB0 hQ
      nlinarith [hu.2]
    have : -(M.u * D) ≤ B * Q M := by nlinarith [hu.1, hu.2, hDabs.1, hDabs.2]
    nlinarith

lemma ccFold_append (M : Instance J) (N : ℕ) (a : Fin J → ℝ) (l : List (Option (Fin J)))
    (o : Option (Fin J)) : ∀ (t : ℕ) (s : CCState J),
    ccFold M N a t s (l ++ [o]) = ccStep M N a (t + l.length) (ccFold M N a t s l) o := by
  induction l with
  | nil => intro t s; simp [ccFold]
  | cons x l ih =>
    intro t s
    simp only [List.cons_append, ccFold, List.length_cons]
    rw [ih]
    congr 1
    omega

lemma ccState_succ (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ)
    (h : List (Option (Fin J))) (s : ℕ) (hs : s < h.length) :
    ccState M N Y a (h.take (s + 1)) =
      ccStep M N a s (ccState M N Y a (h.take s)) h[s] := by
  unfold ccState
  rw [← List.take_append_getElem hs, ccFold_append]
  simp [List.length_take, hs.le]

end CascadeCCAux2

open CascadeCCAux2 in
theorem solution {J : ℕ} (M : Instance J) (T : ℕ) (hT : 0 < T) (y : Fin J → ℝ) (hy : ∀ j, 0 ≤ y j)
    (a : Fin J → ℝ) (ha : IsStationaryOptimal M T y a) (hlam : 0 < M.lam)
    (hau : ∀ j, a j ∈ Set.Ioo 0 M.u) (φ : ℝ) (hφ : IsAdmissible M a φ)
    (k : ℝ) (hk : 1 ≤ k) (N : ℕ) (Y : Fin J → ℕ) (hN : (N : ℝ) = k * T)
    (hY : ∀ j, (Y j : ℝ) = k * y j) (h : List (Option (Fin J))) (hlen : h.length < N)
    (hprev : ∀ s < h.length,
      ccPolicy M N Y a (h.take s) = hatRate M a (ccState M N Y a (h.take s)).corr ∧
        ∀ j, ((ccState M N Y a (h.take s)).inv j : ℝ) =
          (Y j : ℝ) - (s : ℝ) * purchase M a j -
            ((N : ℝ) - s) * (ccState M N Y a (h.take s)).corr j)
    (hdef : ∀ s < h.length, ∀ j : Fin J,
      hatArrival M (hatPurchase M a (ccState M N Y a (h.take s)).corr) j ≠ 0)
    (hsale : ∀ s < h.length, ∀ j : Fin J, h[s]? = some (some j) →
      0 < (ccState M N Y a (h.take s)).inv j)
    (hδ : ‖(ccState M N Y a h).corr‖ < φ / 2) :
    (∀ j, hatRate M a (ccState M N Y a h).corr j ∈ Set.Ioo 0 M.u) ∧
      ccPolicy M N Y a h = hatRate M a (ccState M N Y a h).corr ∧
      (∀ j, 0 < (ccState M N Y a h).inv j) ∧
      ∀ j, ((ccState M N Y a h).inv j : ℝ) =
        (Y j : ℝ) - (h.length : ℝ) * purchase M a j -
          ((N : ℝ) - h.length) * (ccState M N Y a h).corr j := by
  have hA := partA M a hau φ hφ _ hδ
  -- inventory formula
  have hinv : ∀ j, ((ccState M N Y a h).inv j : ℝ) =
        (Y j : ℝ) - (h.length : ℝ) * purchase M a j -
          ((N : ℝ) - h.length) * (ccState M N Y a h).corr j := by
    intro j
    rcases Nat.eq_zero_or_pos h.length with h0 | hpos
    · have : h = [] := List.length_eq_zero_iff.1 h0
      subst this
      simp [ccState, ccFold]
    · obtain ⟨s, hs⟩ : ∃ s, h.length = s + 1 := ⟨h.length - 1, by omega⟩
      have hsl : s < h.length := by omega
      have hst := ccState_succ M N Y a h s hsl
      rw [← hs, List.take_length] at hst
      obtain ⟨hp1, hp2⟩ := hprev s hsl
      have hp2j := hp2 j
      have hpur := purchase_hatRate M a _ (hdef s hsl) j
      have happ : appliedRate M a (ccState M N Y a (h.take s)) =
          hatRate M a (ccState M N Y a (h.take s)).corr := hp1
      have hne : (N : ℝ) - s - 1 ≠ 0 := by
        have : ((s + 1 : ℕ) : ℝ) < N := by exact_mod_cast (hs ▸ hlen)
        push_cast at this; linarith
      rw [hst, hs]
      simp only [ccStep]
      rw [happ, hpur]
      push_cast
      by_cases ho : h[s] = some j
      · have hpos' := hsale s hsl j (by rw [List.getElem?_eq_getElem hsl, ho])
        rw [if_pos ho, if_pos ho, Nat.cast_sub hpos', hp2j]
        push_cast
        field_simp
        ring
      · rw [if_neg ho, if_neg ho, hp2j]
        field_simp
        ring
  have hpos : ∀ j, 0 < (ccState M N Y a h).inv j := by
    intro j
    have h1 := hinv j
    have h2 := (hA j).2
    have h3 := ha.2.1 j
    have hk0 : (0:ℝ) ≤ k := by linarith
    have hYj : (N : ℝ) * purchase M a j ≤ Y j := by
      rw [hN, hY j, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hk0
    have hl : (h.length : ℝ) < N := by exact_mod_cast hlen
    have : (0:ℝ) < ((ccState M N Y a h).inv j : ℝ) := by
      rw [h1]; nlinarith
    exact_mod_cast this
  refine ⟨fun j => (hA j).1, ?_, hpos, hinv⟩
  funext j
  show appliedRate M a (ccState M N Y a h) j = _
  unfold appliedRate
  rw [if_pos ⟨hpos j, Set.Ioo_subset_Icc_self (hA j).1⟩]
