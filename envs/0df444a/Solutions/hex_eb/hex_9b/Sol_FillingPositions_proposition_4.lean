-- Prove2me | solution 1 for FillingPositions.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:34:44.747249+00:00
-- url     : https://prove2.me/submissions/928082b5-e6f2-4cdb-b995-0520a752d0b2

import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
open FillingPositions Finset
theorem solution {N : ℕ} (hN : 2 ≤ N) (a : Mechanism N) :
    (∀ j : Fin N, IsIC a ⟨N - 1, by omega⟩ j) ∧
    ((∀ i k, 0 ≤ a i k) → IsExPostIR a →
      (∀ i j : Fin N, (i : ℕ) + 2 ≤ N → (j : ℕ) ≤ (i : ℕ) + 1 → IsIC a i j) →
      ∀ i j : Fin N, (i : ℕ) + 2 ≤ (j : ℕ) → IsIC a i j) := by
  let top : Fin N := ⟨N-1,by omega⟩
  have ht (j : Fin N) : IsIC a top j := by
    have e : Ici top = {top} := by
      ext k
      simp only [mem_Ici,mem_singleton,Fin.ext_iff,Fin.le_def,top]
      omega
    simp [IsIC,e]
  refine ⟨ht,?_⟩
  intro hn ir ic
  have localIC (i j : Fin N) (h : j.val ≤ i.val+1) : IsIC a i j := by
    by_cases hi : i.val+2 ≤ N
    · exact ic i j hi h
    · have e : i=top := Fin.ext (by dsimp [top]; omega)
      exact e ▸ ht j
  let q := fun j => ∑ k, gridPt N k * a j k
  let p := fun j => ∑ k, a j k
  let u := fun i j => q j - gridPt N i * p j
  have hd : 0 < (N : ℝ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < N by omega)
  have gm : StrictMono (gridPt N) := fun i j h => div_lt_div_of_pos_right (by exact_mod_cast h) hd
  have total (i j) : ∑ k, (gridPt N k-gridPt N i)*a j k = u i j := by simp [u,q,p,sub_mul,sum_sub_distrib,mul_sum]
  have eqsum (i j : Fin N) (hij : i ≤ j) :
      ∑ k ∈ Ici i,(gridPt N k-gridPt N i)*a j k = u i j := by
    rw [← total]
    apply sum_subset (subset_univ _)
    intro k _ hk
    simp [ir j k (lt_of_lt_of_le (lt_of_not_ge fun h => hk (mem_Ici.mpr h)) hij)]
  have signed (i j) (h : IsIC a i j) : u i j ≤ u i i := by
    rw [← total, ← eqsum i i le_rfl]
    apply le_trans _ h
    apply neg_le_neg_iff.mp
    rw [← sum_neg_distrib, ← sum_neg_distrib]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro k _ hk
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gm.monotone (le_of_not_ge fun h => hk (mem_Ici.mpr h)))) (hn j k))
  have step (r s t : Fin N) (hrs : r ≤ s) (hst : s.val+1=t.val) : u r t ≤ u r s := by
    have h1 := signed s t (localIC _ _ (by omega))
    have h2 := signed t s (localIC _ _ (by omega))
    have hst' : s < t := by change s.val < t.val; omega
    have hmon : p t ≤ p s := by
      by_contra! hh
      dsimp [u] at h1 h2
      linarith [mul_pos (sub_pos.mpr (gm hst')) (sub_pos.mpr hh)]
    dsimp [u] at h1 ⊢
    linarith [mul_nonneg (sub_nonneg.mpr (gm.monotone hrs)) (sub_nonneg.mpr hmon)]
  intro i j h
  unfold IsIC
  rw [eqsum i j (by change i.val ≤ j.val; omega),eqsum i i le_rfl]
  have chain (n : ℕ) (hn : i.val+n < N) : u i ⟨i.val+n,hn⟩ ≤ u i i := by
    induction n with
    | zero => simp
    | succ n ih =>
      let s : Fin N := ⟨i.val+n,by omega⟩
      exact (step i s _ (by change i.val ≤ i.val+n; omega) rfl).trans (ih (by omega))
  have eq : j = ⟨i.val+(j.val-i.val), by have := j.isLt; omega⟩ := Fin.ext (by simp; omega)
  exact eq ▸ chain (j.val-i.val) (by have := j.isLt; omega)
