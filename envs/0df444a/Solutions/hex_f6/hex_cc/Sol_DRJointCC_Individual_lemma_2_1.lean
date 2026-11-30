-- Prove2me | solution 1 for DRJointCC.Individual.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:11:44.42522+00:00
-- url     : https://prove2.me/submissions/f8db09ef-d2f8-4dbf-a362-9d999064c568

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace DRJointCC.Individual

/-- Lemma 2.1 (Farkas Lemma), pp. 7–8: for convex `f₀, …, f_p : ℝ^k → ℝ` with a strictly
feasible point, `f₀ ≥ 0` on `{f_i ≤ 0 ∀ i}` iff some `τ ≥ 0` gives
`f₀ + ∑ τ_i f_i ≥ 0` on all of `ℝ^k`. The constraints `i = 1, …, p` are indexed by `Fin p`. -/
theorem _root_.solution {k p : ℕ} (f0 : (Fin k → ℝ) → ℝ) (f : Fin p → (Fin k → ℝ) → ℝ)
    (hf0 : ConvexOn ℝ Set.univ f0) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hslater : ∃ ξbar : Fin k → ℝ, ∀ i, f i ξbar < 0) :
    (∀ ξ, (∀ i, f i ξ ≤ 0) → 0 ≤ f0 ξ) ↔
      ∃ τ : Fin p → ℝ, (∀ i, 0 ≤ τ i) ∧ ∀ ξ, 0 ≤ f0 ξ + ∑ i, τ i * f i ξ  := by
  classical
  constructor
  swap
  · rintro ⟨τ, hτ, h⟩ ξ hξ
    have h1 : ∑ i, τ i * f i ξ ≤ 0 := Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hτ i) (hξ i))
    have h2 := h ξ
    linarith
  intro hyp
  let A : Set ((Fin p → ℝ) × ℝ) := {q | ∃ ξ, (∀ i, f i ξ < q.1 i) ∧ f0 ξ < q.2}
  let B : Set ((Fin p → ℝ) × ℝ) := {q | (∀ i, q.1 i ≤ 0) ∧ q.2 ≤ 0}
  have Ao : IsOpen A := by
    have e : A = ⋃ ξ, {q : (Fin p → ℝ) × ℝ | (∀ i, f i ξ < q.1 i) ∧ f0 ξ < q.2} := by
      ext q; simp [A]
    rw [e]
    refine isOpen_iUnion (fun ξ => ?_)
    have e2 : {q : (Fin p → ℝ) × ℝ | (∀ i, f i ξ < q.1 i) ∧ f0 ξ < q.2}
        = (⋂ i, {q : (Fin p → ℝ) × ℝ | f i ξ < q.1 i}) ∩ {q | f0 ξ < q.2} := by
      ext q; simp
    rw [e2]
    have c1 : ∀ i : Fin p, Continuous fun q : (Fin p → ℝ) × ℝ => q.1 i := fun i => by fun_prop
    exact (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (c1 i))).inter
      (isOpen_lt continuous_const continuous_snd)
  have Ac : Convex ℝ A := by
    rintro q ⟨x, hx, hx0⟩ r ⟨y, hy, hy0⟩ a b ha hb hab
    have strict : ∀ u v U V : ℝ, u < U → v < V → a * u + b * v < a * U + b * V := by
      intro u v U V h1 h2
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
      · have := mul_lt_mul_of_pos_left h1 h
        have := mul_le_mul_of_nonneg_left h2.le hb
        linarith
    refine ⟨a • x + b • y, fun i => ?_, ?_⟩
    · have hc := (hf i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hc
      refine lt_of_le_of_lt hc ?_
      show _ < a * q.1 i + b * r.1 i
      exact strict _ _ _ _ (hx i) (hy i)
    · have hc := hf0.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hc
      refine lt_of_le_of_lt hc ?_
      show _ < a * q.2 + b * r.2
      exact strict _ _ _ _ hx0 hy0
  have Bc : Convex ℝ B := by
    rintro q ⟨hq, hq0⟩ r ⟨hr, hr0⟩ a b ha hb _
    refine ⟨fun i => ?_, ?_⟩
    · show a * q.1 i + b * r.1 i ≤ 0
      have h1 := mul_nonpos_of_nonneg_of_nonpos ha (hq i)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb (hr i)
      linarith
    · show a * q.2 + b * r.2 ≤ 0
      have h1 := mul_nonpos_of_nonneg_of_nonpos ha hq0
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb hr0
      linarith
  have disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro q ⟨ξ, h1, h2⟩ ⟨h3, h4⟩
    have := hyp ξ (fun i => le_trans (h1 i).le (h3 i))
    linarith
  obtain ⟨φ, s, hA, hB⟩ := geometric_hahn_banach_open Ac Ao Bc disj
  have s0 : s ≤ 0 := by
    have := hB (0, 0) ⟨fun _ => le_rfl, le_rfl⟩
    have e : φ ((0, 0) : (Fin p → ℝ) × ℝ) = 0 := map_zero φ
    linarith
  have nn : ∀ b ∈ B, 0 ≤ φ b := by
    intro b hb
    by_contra h
    have h' : φ b < 0 := not_le.1 h
    set t : ℝ := (s - 1) / φ b with ht
    have t0 : 0 ≤ t := div_nonneg_of_nonpos (by linarith) h'.le
    have mem : t • b ∈ B := by
      refine ⟨fun i => ?_, ?_⟩
      · exact mul_nonpos_of_nonneg_of_nonpos t0 (hb.1 i)
      · exact mul_nonpos_of_nonneg_of_nonpos t0 hb.2
    have h1 := hB _ mem
    rw [map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ h'.ne] at h1
    linarith
  set l : Fin p → ℝ := fun i => - φ ((Pi.single i 1 : Fin p → ℝ), 0) with hl
  set mu : ℝ := - φ (0, 1) with hmu
  have rep : ∀ (u : Fin p → ℝ) (v : ℝ), φ (u, v) = -(∑ i, l i * u i) - mu * v := by
    intro u v
    have e : ((u, v) : (Fin p → ℝ) × ℝ) = (∑ i, u i • ((Pi.single i 1 : Fin p → ℝ), (0:ℝ))) + v • ((0 : Fin p → ℝ), (1:ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
        exact pi_eq_sum_univ' u
      · simp [Prod.snd_sum]
    rw [e, map_add, map_sum, map_smul]
    have : ∀ i, φ (u i • ((Pi.single i 1 : Fin p → ℝ), (0:ℝ))) = -(l i * u i) := by
      intro i
      rw [map_smul, smul_eq_mul, hl]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_neg_distrib, smul_eq_mul, hmu]
    ring
  have l0 : ∀ i, 0 ≤ l i := by
    intro i
    have mem : (-(Pi.single i 1 : Fin p → ℝ), (0:ℝ)) ∈ B := by
      refine ⟨fun j => ?_, le_rfl⟩
      show -((Pi.single i 1 : Fin p → ℝ) j) ≤ 0
      rw [Pi.single_apply]; split_ifs <;> norm_num
    have h := nn _ mem
    have e : (-(Pi.single i 1 : Fin p → ℝ), (0:ℝ)) = -((Pi.single i 1 : Fin p → ℝ), (0:ℝ)) := by
      rw [Prod.neg_mk, neg_zero]
    rw [e, map_neg] at h
    exact h
  have mu0 : 0 ≤ mu := by
    have mem : ((0 : Fin p → ℝ), (-1:ℝ)) ∈ B := ⟨fun _ => le_rfl, by norm_num⟩
    have h := nn _ mem
    rw [rep] at h
    simpa using h
  have key : ∀ ξ, 0 ≤ (∑ i, l i * f i ξ) + mu * f0 ξ := by
    intro ξ
    by_contra h
    have h' : (∑ i, l i * f i ξ) + mu * f0 ξ < 0 := not_le.1 h
    set S := ∑ i, l i with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => l0 i)
    set e : ℝ := -((∑ i, l i * f i ξ) + mu * f0 ξ) / (2 * (S + mu + 1)) with he
    have e0 : 0 < e := div_pos (by linarith) (by linarith)
    have mem : ((fun i => f i ξ + e), f0 ξ + e) ∈ A := ⟨ξ, fun i => by show _ < f i ξ + e; linarith, by show _ < f0 ξ + e; linarith⟩
    have h1 := hA _ mem
    rw [rep] at h1
    have h2 : ∑ i, l i * (f i ξ + e) = (∑ i, l i * f i ξ) + S * e := by
      rw [hS, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h2] at h1
    have h3 : e * (2 * (S + mu + 1)) = -((∑ i, l i * f i ξ) + mu * f0 ξ) := by
      rw [he, div_mul_cancel₀]
      positivity
    nlinarith
  have mupos : 0 < mu := by
    rcases mu0.eq_or_lt with h | h
    swap
    · exact h
    exfalso
    obtain ⟨x, hx⟩ := hslater
    have k1 := key x
    rw [← h, zero_mul, add_zero] at k1
    have terms : ∀ i ∈ (Finset.univ : Finset (Fin p)), l i * f i x ≤ 0 := fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (l0 i) (hx i).le
    have z : ∑ i, l i * f i x = 0 := le_antisymm (Finset.sum_nonpos terms) k1
    have lz : ∀ i, l i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonpos terms).1 z i (Finset.mem_univ _)
      exact (mul_eq_zero.1 this).resolve_right (hx i).ne
    have mem : ((fun i => f i x + 1), f0 x + 1) ∈ A := ⟨x, fun i => by show _ < f i x + 1; linarith, by show _ < f0 x + 1; linarith⟩
    have h1 := hA _ mem
    rw [rep, ← h] at h1
    simp only [lz, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero] at h1
    have h2 : φ ((0, -1) : (Fin p → ℝ) × ℝ) = 0 := by
      rw [rep, ← h]; simp [lz]
    have : s ≤ 0 := s0
    linarith
  refine ⟨fun i => l i / mu, fun i => div_nonneg (l0 i) mupos.le, fun ξ => ?_⟩
  have k1 := key ξ
  have e : f0 ξ + ∑ i, l i / mu * f i ξ = ((∑ i, l i * f i ξ) + mu * f0 ξ) / mu := by
    rw [add_div, mul_div_cancel_left₀ _ mupos.ne', Finset.sum_div, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e]
  exact div_nonneg k1 mupos.le


end DRJointCC.Individual

