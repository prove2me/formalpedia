-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.first_batch_reports_nothing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:05:47.593234+00:00
-- url     : https://prove2.me/submissions/31c7ead6-a83c-4800-b581-0d43c9fdb72f

import Theorems.hex_e3.hex_39.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_network
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma tf_cut_empty (G : Network) : cut G ∅ = 0 := by
  unfold cut weight; simp

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) (hP : 0 < P)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- the first batch J = {h} at threshold U = 2L = 32: the Lemma 3.1 oracle call returns
    -- the empty region, so the batch reports no cut below U and the incumbent is unchanged
    (O ⟨enclosureNetwork G {1} 32 z, 0, z⟩).shore.erase z = ∅ ∧
    -- the reference parameters for P = 128: n = 258 vertices, d₀ = ⌈√n⌉ = 17, and the guess
    -- L = 16 is good for λ = 17 (L ≤ λ < 2L)
    (univ.image e).card = 2 * P + 2 ∧ ⌈Real.sqrt (2 * 128 + 2)⌉₊ = 17 ∧
    ((16 : ℝ) ≤ 17 ∧ (17 : ℝ) < 2 * 16) := by
  intro e G
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hxy
    · cases x <;> cases y <;> simp_all
    · cases x <;> split_ifs at hxy <;> omega
    · cases y <;> split_ifs at hxy <;> omega
    · have : (i : ℕ) = j ∧ x = y := by
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [Fin.ext this.1, this.2]
  obtain ⟨hV, hpair, -, hh, hhval⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_network P
  have h0 : (0 : ℕ) ∈ G.vertices := mem_image.2 ⟨.inl false, mem_univ _, by simp [e]⟩
  have h1 : (1 : ℕ) ∈ G.vertices := mem_image.2 ⟨.inl true, mem_univ _, by simp [e]⟩
  have hbound : ∀ v : Trace.TV P, e v < 2 * P + 2 := by
    intro v
    rcases v with x | ⟨i, x⟩
    · cases x <;> simp [e]
    · have := i.isLt; cases x <;> simp [e] <;> omega
  have hzV : z ∉ G.vertices := by
    intro h
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    have := hbound v; omega
  have hJ : ({1} : Finset ℕ) ⊆ G.vertices \ {0} := by
    intro x hx; rw [mem_singleton] at hx; subst hx
    exact mem_sdiff.2 ⟨h1, by simp⟩
  obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO G hV 0 h0
    {1} hJ 32 (by norm_num) z hzV (fun _ => 0)
  set B := (O ⟨enclosureNetwork G {1} 32 z, 0, z⟩).shore.erase z with hBdef
  have hcard : (univ.image e).card = 2 * P + 2 := by
    rw [card_image_of_injective _ he, card_univ]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]; ring
  refine ⟨?_, hcard, ?_, by norm_num⟩
  · by_contra hne
    have hBne : B.Nonempty := nonempty_iff_ne_empty.2 hne
    have hBroot : RootSide G 0 B := by
      refine ⟨fun x hx => (mem_sdiff.1 (hEnc.1 hx)).1, hBne, fun h => ?_⟩
      have := hEnc.1 h; simp at this
    have hle := hEnc.2 ∅ (empty_subset _)
    unfold enclosureObjective at hle
    simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, tf_cut_empty] at hle
    by_cases h1B : (1 : ℕ) ∈ B
    · have hge : cut G {1} ≤ cut G B := hh.2 B ⟨hBroot, h1B⟩
      have hc : (({1} : Finset ℕ) ∩ B).card = 1 := by
        rw [show ({1} : Finset ℕ) ∩ B = {1} from inter_eq_left.2 (singleton_subset_iff.2 h1B)]; rfl
      rw [hc] at hle
      rw [hhval] at hge
      have : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      push_cast at hle
      linarith
    · have hc : (({1} : Finset ℕ) ∩ B).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx; rw [mem_inter, mem_singleton] at hx; exact h1B (hx.1 ▸ hx.2)
      rw [hc] at hle
      obtain ⟨hR, hv⟩ := hpair ⟨0, hP⟩
      have := hR.2 B hBroot
      push_cast at hle
      linarith
  · rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [show ((17 - 1 : ℕ) : ℝ) = 16 by norm_num]
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_le_left (by norm_num)]; norm_num
