-- Prove2me | solution 1 for IdentifyControl.KR.theorem_2_3_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:15:31.750845+00:00
-- url     : https://prove2.me/submissions/35ef335b-83d4-4601-9441-54c9fe6806cd

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

-- ===== Solutions/IC23D.lean =====
section

set_option autoImplicit false

/-! # Russo–Margulis: the derivative of `q ↦ μ_q(𝓕)` is the total influence -/

namespace IC23D

open IdentifyControl.KR Finset

variable {N : ℕ}

/-- weight of a set -/
noncomputable def wt (q : ℝ) (F : Finset (Fin N)) : ℝ := q ^ F.card * (1 - q) ^ (N - F.card)

/-- the derivative of the weight of `G` -/
noncomputable def dw (q : ℝ) (G : Finset (Fin N)) : ℝ :=
  (G.card : ℝ) * (q ^ (G.card - 1) * (1 - q) ^ (N - G.card)) -
    ((N - G.card : ℕ) : ℝ) * (q ^ G.card * (1 - q) ^ (N - G.card - 1))

lemma hasDerivAt_wt (q : ℝ) (G : Finset (Fin N)) : HasDerivAt (fun x => wt x G) (dw q G) q := by
  have h1 := hasDerivAt_pow G.card q
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (N - G.card))
      (((N - G.card : ℕ) : ℝ) * (1 - q) ^ (N - G.card - 1) * (-1)) q := by
    have := ((hasDerivAt_id' q).const_sub (1 : ℝ)).fun_pow (N - G.card)
    exact this
  have h : HasDerivAt (fun x : ℝ => x ^ G.card * (1 - x) ^ (N - G.card))
      ((G.card : ℝ) * q ^ (G.card - 1) * (1 - q) ^ (N - G.card) +
        q ^ G.card * (((N - G.card : ℕ) : ℝ) * (1 - q) ^ (N - G.card - 1) * (-1))) q := h1.fun_mul h2
  unfold wt dw
  refine h.congr_deriv ?_
  ring

lemma ins_fiber {i : Fin N} {G : Finset (Fin N)} (hi : i ∈ G) :
    univ.filter (fun F : Finset (Fin N) => insert i F = G) = {G, G.erase i} := by
  ext F
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h
    by_cases hF : i ∈ F
    · left; rw [← h, insert_eq_of_mem hF]
    · right; rw [← h, erase_insert hF]
  · rintro (h | h)
    · rw [h, insert_eq_of_mem hi]
    · rw [h, insert_erase hi]

lemma ins_fiber_empty {i : Fin N} {G : Finset (Fin N)} (hi : i ∉ G) :
    univ.filter (fun F : Finset (Fin N) => insert i F = G) = ∅ := by
  ext F
  simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h; exact hi (h ▸ mem_insert_self i F)

lemma ers_fiber {i : Fin N} {G : Finset (Fin N)} (hi : i ∉ G) :
    univ.filter (fun F : Finset (Fin N) => F.erase i = G) = {G, insert i G} := by
  ext F
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h
    by_cases hF : i ∈ F
    · right; rw [← h, insert_erase hF]
    · left; rw [← h, erase_eq_of_notMem hF]
  · rintro (h | h)
    · rw [h, erase_eq_of_notMem hi]
    · rw [h, erase_insert hi]

lemma ers_fiber_empty {i : Fin N} {G : Finset (Fin N)} (hi : i ∈ G) :
    univ.filter (fun F : Finset (Fin N) => F.erase i = G) = ∅ := by
  ext F
  simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h; exact notMem_erase i F (h ▸ hi)

lemma a_val (q : ℝ) {i : Fin N} {G : Finset (Fin N)} :
    ∑ F ∈ univ.filter (fun F : Finset (Fin N) => insert i F = G), wt q F =
      if i ∈ G then q ^ (G.card - 1) * (1 - q) ^ (N - G.card) else 0 := by
  split_ifs with hi
  · rw [ins_fiber hi, sum_pair (erase_ssubset hi).ne']
    · unfold wt
      rw [card_erase_of_mem hi]
      have hk : 1 ≤ G.card := card_pos.mpr ⟨i, hi⟩
      have hN : G.card ≤ N := by simpa using card_le_univ G
      obtain ⟨m, hm⟩ : ∃ m, G.card = m + 1 := ⟨G.card - 1, by omega⟩
      rw [hm, show m + 1 - 1 = m by omega, show N - m = (N - (m + 1)) + 1 by omega]
      ring
  · rw [ins_fiber_empty hi, sum_empty]

lemma b_val (q : ℝ) {i : Fin N} {G : Finset (Fin N)} :
    ∑ F ∈ univ.filter (fun F : Finset (Fin N) => F.erase i = G), wt q F =
      if i ∈ G then 0 else q ^ G.card * (1 - q) ^ (N - G.card - 1) := by
  split_ifs with hi
  · rw [ers_fiber_empty hi, sum_empty]
  · have hne : G ≠ insert i G := fun h => hi (h ▸ mem_insert_self i G)
    rw [ers_fiber hi, sum_pair hne]
    unfold wt
    rw [card_insert_of_notMem hi]
    have hlt : G.card < N := by
      have := card_lt_univ_of_notMem hi
      simpa using this
    obtain ⟨d, hd⟩ : ∃ d, N - G.card = d + 1 := ⟨N - G.card - 1, by omega⟩
    rw [show N - (G.card + 1) = d by omega, hd, show d + 1 - 1 = d by omega]
    ring

/-- `μ_q {F : F ∪ {i} ∈ 𝓕}` written as a sum over `𝓕`. -/
lemma muA (q : ℝ) (𝓕 : Finset (Finset (Fin N))) (i : Fin N) :
    muP q (univ.filter fun F : Finset (Fin N) => insert i F ∈ 𝓕) =
      ∑ G ∈ 𝓕, if i ∈ G then q ^ (G.card - 1) * (1 - q) ^ (N - G.card) else 0 := by
  unfold muP
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun F : Finset (Fin N) => insert i F ∈ 𝓕) (t := 𝓕)
    (g := fun F => insert i F) (fun F hF => (mem_filter.mp hF).2)]
  refine sum_congr rfl fun G hG => ?_
  rw [← a_val q]
  unfold wt
  congr 1
  ext F
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h ▸ hG, h⟩

lemma muB (q : ℝ) (𝓕 : Finset (Finset (Fin N))) (i : Fin N) :
    muP q (univ.filter fun F : Finset (Fin N) => F.erase i ∈ 𝓕) =
      ∑ G ∈ 𝓕, if i ∈ G then 0 else q ^ G.card * (1 - q) ^ (N - G.card - 1) := by
  unfold muP
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun F : Finset (Fin N) => F.erase i ∈ 𝓕) (t := 𝓕)
    (g := fun F => F.erase i) (fun F hF => (mem_filter.mp hF).2)]
  refine sum_congr rfl fun G hG => ?_
  rw [← b_val q]
  unfold wt
  congr 1
  ext F
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h ▸ hG, h⟩

lemma infl_eq (q : ℝ) (𝓕 : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    (i : Fin N) :
    inflP q 𝓕 i = muP q (univ.filter fun F : Finset (Fin N) => insert i F ∈ 𝓕) -
      muP q (univ.filter fun F : Finset (Fin N) => F.erase i ∈ 𝓕) := by
  have hsub : (univ.filter fun F : Finset (Fin N) => F.erase i ∈ 𝓕) ⊆
      univ.filter fun F : Finset (Fin N) => insert i F ∈ 𝓕 := by
    intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF ⊢
    exact hmono _ hF _ (fun x hx => mem_insert_of_mem (mem_of_mem_erase hx))
  have hset : (univ.filter fun F : Finset (Fin N) =>
      xor (decide (insert i F ∈ 𝓕)) (decide (F.erase i ∈ 𝓕)) = true) =
      (univ.filter fun F : Finset (Fin N) => insert i F ∈ 𝓕) \ (univ.filter fun F : Finset (Fin N) => F.erase i ∈ 𝓕) := by
    ext F
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    have := @hsub F
    simp only [mem_filter, mem_univ, true_and] at this
    by_cases h1 : insert i F ∈ 𝓕 <;> by_cases h2 : F.erase i ∈ 𝓕 <;> simp_all
  unfold inflP
  rw [hset]
  unfold muP
  rw [sum_sdiff_eq_sub hsub]

theorem deriv_main {N : ℕ} (𝓕 : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q => muP q 𝓕) (∑ i, inflP p 𝓕 i) p := by
  have h : HasDerivAt (fun q => ∑ G ∈ 𝓕, wt q G) (∑ G ∈ 𝓕, dw p G) p :=
    HasDerivAt.fun_sum (fun G _ => hasDerivAt_wt p G)
  have hf : (fun q => muP q 𝓕) = fun q => ∑ G ∈ 𝓕, wt q G := rfl
  rw [hf]
  convert h using 1
  simp only [infl_eq p 𝓕 hmono, muA, muB, sum_sub_distrib]
  rw [sum_comm, sum_comm (s := univ)]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun G _ => ?_
  unfold dw
  have : (univ.filter fun i : Fin N => i ∉ G) = univ \ G := by ext; simp
  rw [sum_ite_mem, sum_ite, sum_const_zero, zero_add, sum_const, sum_const]
  rw [univ_inter, nsmul_eq_mul, nsmul_eq_mul, this, card_univ_sdiff, Fintype.card_fin]

end IC23D

end

open IdentifyControl.KR

theorem solution {N : ℕ} (𝓕 : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q => muP q 𝓕) (∑ i, inflP p 𝓕 i) p :=
  IC23D.deriv_main 𝓕 hmono hp0 hp1
