-- Prove2me | solution 1 for IDPDilation.idp_vertex_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:06:46.260182+00:00
-- url     : https://prove2.me/submissions/09f2bdee-c4e5-4010-a173-1990b0fc425f

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

open FourBlockIP.FPT

theorem solution {n : ℕ} (Q : Set (Fin n → ℝ)) (hconv : Convex ℝ Q)
    (hQ : HasIDP Q) (v : Fin n → ℝ) (hv : IsVertex v Q) (k : ℕ) (hk : 1 ≤ k)
    (z : Fin n → ℤ) (hz : castVec z = (k : ℝ) • v) :
    ∃ y : Fin n → ℤ, castVec y = v := by
  classical
  have hvQ : v ∈ Q := hv.1
  have hmem : castVec z ∈ (k : ℝ) • Q := Set.mem_smul_set.mpr ⟨v, hvQ, hz.symm⟩
  obtain ⟨xs, hxs, hsum⟩ := hQ k z hmem
  have hcs : castVec z = ∑ j, castVec (xs j) := by
    rw [hsum]; funext i; simp [castVec, Finset.sum_apply]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨xs 0, ?_⟩
  rw [Fin.sum_univ_succ] at hcs
  rcases Nat.eq_zero_or_pos k' with h0 | hpos
  · subst h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hcs
    rw [← hcs, hz]; simp
  · set q : Fin n → ℝ := (1 / (k' : ℝ)) • ∑ i : Fin k', castVec (xs i.succ) with hq
    have hkpos : (0 : ℝ) < k' := by exact_mod_cast hpos
    have hqQ : q ∈ Q := by
      rw [hq, Finset.smul_sum]
      apply hconv.sum_mem
      · intro i _; positivity
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      · intro i _; exact hxs i.succ
    have hsumq : ∑ i : Fin k', castVec (xs i.succ) = (k' : ℝ) • q := by
      rw [hq, smul_smul, mul_one_div_cancel hkpos.ne', one_smul]
    clear_value q
    have hseg : v ∈ openSegment ℝ (castVec (xs 0)) q := by
      refine ⟨1 / ((k' : ℝ) + 1), (k' : ℝ) / ((k' : ℝ) + 1), by positivity, by positivity,
        by field_simp; ring_nf, ?_⟩
      have hz' : ((k' : ℝ) + 1) • v = castVec (xs 0) + (k' : ℝ) • q := by
        rw [← hsumq, ← hcs, hz]; push_cast; ring_nf
      have hne : ((k' : ℝ) + 1) ≠ 0 := by positivity
      have : v = (1 / ((k' : ℝ) + 1)) • (castVec (xs 0) + (k' : ℝ) • q) := by
        rw [← hz', smul_smul, one_div_mul_cancel hne, one_smul]
      rw [this, smul_add, smul_smul]
      congr 1
      ring_nf
    exact hv.2 (hxs 0) hqQ hseg
