-- Prove2me | solution 1 for ProperEqExtensive.Sec5.nf_polymatrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:42:08.559894+00:00
-- url     : https://prove2.me/submissions/12861eb7-c8dc-4d74-b397-49a64f1d964b

import Mathlib
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

lemma mem_acts (a : ℕ) (σ : Fin (a + 2)) (j : Fin 1) : σ ∈ (nfTFDP a).acts j ↔ σ ≠ 0 := by
  simp [TFDP.acts, Subsingleton.elim j 0]

lemma sum_acts (a : ℕ) (j : Fin 1) (f : Fin (a + 2) → ℝ) :
    ∑ σ ∈ (nfTFDP a).acts j, f σ = ∑ c : Fin (a + 1), f c.succ := by
  have : (nfTFDP a).acts j = Finset.univ.filter (fun σ : Fin (a + 2) => σ ≠ 0) := by
    ext σ; rw [mem_acts]; simp
  rw [this, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

lemma seqPoly_sum (a : ℕ) (x : Fin (a + 2) → ℝ) (hx : x ∈ (nfTFDP a).seqPoly) :
    ∑ c : Fin (a + 1), x c.succ = 1 := by
  obtain ⟨h0, hf, -⟩ := hx
  have := hf 0
  rw [sum_acts] at this
  rw [← this]; exact h0

lemma U_nf (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ) (i : Fin n)
    (x : (nfEFG n a u).Profile) :
    (nfEFG n a u).U i x = ∑ s : (∀ j, Fin (a j + 1)), (u i s : ℝ) * ∏ k, x k (s k).succ := by
  unfold EFG.U
  simp only [nfEFG]
  rw [List.map_map, Finset.sum_map_toList]
  rfl

lemma key {n : ℕ} {a : Fin n → ℕ} (y : ∀ k, Fin (a k + 1) → ℝ) (hy : ∀ k, ∑ t, y k t = 1)
    (i j : Fin n) (hij : i ≠ j) (G : Fin (a i + 1) → ℝ) (H : Fin (a j + 1) → ℝ) :
    ∑ s : (∀ k, Fin (a k + 1)), G (s i) * H (s j) * ∏ k, y k (s k) =
      (∑ t, G t * y i t) * (∑ t, H t * y j t) := by
  let φ : ∀ k, Fin (a k + 1) → ℝ := fun k t =>
    (if h : k = i then G (h ▸ t) else if h' : k = j then H (h' ▸ t) else 1) * y k t
  have hφi : ∀ t, φ i t = G t * y i t := fun t => by simp [φ]
  have hφj : ∀ t, φ j t = H t * y j t := fun t => by simp [φ, hij.symm]
  have hφo : ∀ k, k ≠ i → k ≠ j → ∀ t, φ k t = y k t := fun k h1 h2 t => by simp [φ, h1, h2]
  have e1 : ∀ s : (∀ k, Fin (a k + 1)), G (s i) * H (s j) * ∏ k, y k (s k) = ∏ k, φ k (s k) := by
    intro s
    have hsplit : ∀ f : Fin n → ℝ, ∏ k, f k = f i * f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k := by
      intro f
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
    rw [hsplit (fun k => φ k (s k)), hsplit (fun k => y k (s k)), hφi, hφj]
    rw [Finset.prod_congr rfl (fun k hk => hφo k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk) (s k))]
    ring
  rw [Finset.sum_congr rfl (fun s _ => e1 s), ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [Finset.prod_eq_one (fun k hk => by
    rw [Finset.sum_congr rfl (fun t _ => hφo k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk) t)]
    exact hy k)]
  simp only [hφi, hφj, mul_one]

theorem nf_polymatrix' (n : ℕ) (a : Fin n → ℕ) (A : ∀ i j : Fin n, Fin (a i + 1) → Fin (a j + 1) → ℚ) :
    (nfEFG n a (fun i s => ∑ j ∈ Finset.univ.erase i, A i j (s i) (s j))).IsPolymatrix := by
  intro i
  refine ⟨fun j σ τ => Fin.cases 0 (fun b => Fin.cases 0 (fun c => (A i j b c : ℝ)) τ) σ,
    fun x hx => ?_⟩
  rw [U_nf]
  have hy : ∀ k, ∑ t : Fin (a k + 1), x k t.succ = 1 := fun k => seqPoly_sum _ _ (hx k)
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hdec : ∀ s : (∀ k, Fin (a k + 1)), (A i j (s i) (s j) : ℝ) * ∏ k, x k (s k).succ =
      ∑ c, (A i j (s i) c : ℝ) * (if s j = c then 1 else 0) * ∏ k, x k (s k).succ := by
    intro s
    rw [← Finset.sum_mul]
    congr 1
    simp [Finset.sum_ite_eq]
  have hR : ∑ σ : Fin (a i + 2), ∑ τ : Fin (a j + 2),
      (Fin.cases 0 (fun b => Fin.cases 0 (fun c => (A i j b c : ℝ)) τ) σ : ℝ) * x i σ * x j τ =
      ∑ b : Fin (a i + 1), ∑ c : Fin (a j + 1), (A i j b c : ℝ) * x i b.succ * x j c.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.cases_succ]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, zero_add]
  have hk := fun c : Fin (a j + 1) => key (fun k (t : Fin (a k + 1)) => x k t.succ) hy i j hij
    (fun b => (A i j b c : ℝ)) (fun t => if t = c then 1 else 0)
  rw [hR, Finset.sum_congr rfl (fun s _ => hdec s), Finset.sum_comm,
    Finset.sum_congr rfl (fun c _ => hk c)]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_mul]

end ProperEqExtensive.Sec5

open ProperEqExtensive in
theorem solution (n : ℕ) (a : Fin n → ℕ) (A : ∀ i j : Fin n, Fin (a i + 1) → Fin (a j + 1) → ℚ) :
    (nfEFG n a (fun i s => ∑ j ∈ Finset.univ.erase i, A i j (s i) (s j))).IsPolymatrix :=
  ProperEqExtensive.Sec5.nf_polymatrix' n a A
