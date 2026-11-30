-- Prove2me | solution 1 for LinExchangeSP.ZPlus.theorem_6_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T11:05:16.570253+00:00
-- url     : https://prove2.me/submissions/d0fab0b4-2031-4fa2-b4b5-bdc93bc18e69

import Mathlib
import Definitions.hex_7e.hex_07.Def_LinExchangeSP_ZPlus_Setting
import Theorems.hex_00.hex_b6.Thm_LinExchangeSP_ZPlus_theorem_6_4_square

namespace LinExchangeSP.ZPlus
namespace RootAux

open Classical

noncomputable section

variable {k t : ℕ}

/-- Columns `j < k` with positive diagonal entry. -/
noncomputable def S (M : Matrix (Fin k) (Fin t) ℚ) : Finset (Fin t) :=
  Finset.univ.filter (fun j => ∃ h : (j : ℕ) < k, 0 < M ⟨j, h⟩ j)

lemma mem_S {M : Matrix (Fin k) (Fin t) ℚ} {j : Fin t} :
    j ∈ S M ↔ ∃ h : (j : ℕ) < k, 0 < M ⟨j, h⟩ j := by
  simp [S]

lemma col_zero {M : Matrix (Fin k) (Fin t) ℚ} (hM : IsZPlus M) {j : Fin t} (hj : j ∉ S M)
    (i : Fin k) : M i j = 0 := by
  have hle : ∀ i' : Fin k, M i' j ≤ 0 := by
    intro i'
    by_cases h : (i' : ℕ) = j
    · have hlt : (j : ℕ) < k := h ▸ i'.isLt
      have hn : ¬ 0 < M ⟨j, hlt⟩ j := fun hp => hj (mem_S.2 ⟨hlt, hp⟩)
      have : i' = ⟨j, hlt⟩ := Fin.ext h
      subst this; exact not_lt.1 hn
    · exact hM.1 i' j h
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun i' _ => hle i')).1
    (le_antisymm (Finset.sum_nonpos (fun i' _ => hle i')) (hM.2 j)) i (Finset.mem_univ _)

/-- Reindexing equivalence. -/
noncomputable def e (M : Matrix (Fin k) (Fin t) ℚ) : Fin (S M).card ≃ S M := (S M).equivFin.symm

def rowOf (M : Matrix (Fin k) (Fin t) ℚ) (a : Fin (S M).card) : Fin k :=
  ⟨((e M a : S M) : Fin t), (mem_S.1 (e M a).2).1⟩

lemma rowOf_injective (M : Matrix (Fin k) (Fin t) ℚ) : Function.Injective (rowOf M) := by
  intro a a' h
  have h1 : ((e M a : S M) : Fin t) = ((e M a' : S M) : Fin t) :=
    Fin.ext (by have h2 := congrArg Fin.val h; exact h2)
  exact (e M).injective (Subtype.ext h1)

def MS (M : Matrix (Fin k) (Fin t) ℚ) : Matrix (Fin (S M).card) (Fin (S M).card) ℚ :=
  fun a a' => M (rowOf M a) (e M a')

def γS (M : Matrix (Fin k) (Fin t) ℚ) (b : Fin k → ℚ) : Fin (S M).card → ℚ :=
  fun a => b (rowOf M a)

def restr (M : Matrix (Fin k) (Fin t) ℚ) (x : Fin t → ℝ) : Fin (S M).card → ℝ :=
  fun a => x (e M a)

lemma sum_reindex (M : Matrix (Fin k) (Fin t) ℚ) (g : Fin t → ℝ) (hg : ∀ j, j ∉ S M → g j = 0) :
    ∑ j, g j = ∑ a, g (e M a) := by
  rw [← Finset.sum_subset (Finset.subset_univ (S M)) (fun j _ hj => hg j hj)]
  rw [← Finset.sum_coe_sort (S M) g]
  exact (Equiv.sum_comp (e M) (fun j : S M => g j)).symm

lemma rowVal_MS {M : Matrix (Fin k) (Fin t) ℚ} (hM : IsZPlus M) (x : Fin t → ℝ)
    (a : Fin (S M).card) : rowVal M x (rowOf M a) = rowVal (MS M) (restr M x) a := by
  unfold rowVal
  rw [sum_reindex M]
  · rfl
  · intro j hj; simp [col_zero hM hj]

lemma row_nonpos {M : Matrix (Fin k) (Fin t) ℚ} (hM : IsZPlus M) {i : Fin k}
    (hi : ∀ a, rowOf M a ≠ i) (j : Fin t) : M i j ≤ 0 := by
  by_cases h : (i : ℕ) = j
  · by_cases hj : j ∈ S M
    · exfalso
      apply hi ((e M).symm ⟨j, hj⟩)
      apply Fin.ext
      simp [rowOf, h]
    · exact le_of_eq (col_zero hM hj i)
  · exact hM.1 i j h

lemma mem_poly_iff {M : Matrix (Fin k) (Fin t) ℚ} (hM : IsZPlus M) (b : Fin k → ℚ)
    (hb : ∀ i, 0 < b i) {x : Fin t → ℝ} (hx : ∀ j, 0 ≤ x j) :
    x ∈ polyhedron M b ↔ restr M x ∈ polyhedron (MS M) (γS M b) := by
  constructor
  · rintro ⟨-, hr⟩
    refine ⟨fun a => hx _, fun a => ?_⟩
    rw [← rowVal_MS hM]; exact hr _
  · rintro ⟨-, hr⟩
    refine ⟨hx, fun i => ?_⟩
    by_cases hi : ∃ a, rowOf M a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [rowVal_MS hM]; exact hr a
    · push Not at hi
      have h0 : rowVal M x i ≤ 0 := by
        unfold rowVal
        refine Finset.sum_nonpos (fun j _ => ?_)
        exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast row_nonpos hM hi j) (hx j)
      have := hb i
      have : (0 : ℝ) < b i := by exact_mod_cast this
      linarith

lemma MS_isZPlus {M : Matrix (Fin k) (Fin t) ℚ} (hM : IsZPlus M) : IsZPlus (MS M) := by
  refine ⟨fun a a' h => ?_, fun a' => ?_⟩
  · apply hM.1
    intro h'
    apply h
    have : e M a = e M a' := Subtype.ext (Fin.ext h')
    rw [(e M).injective this]
  · have hsplit := Finset.sum_sdiff (Finset.subset_univ ((Finset.univ : Finset (Fin (S M).card)).image
      (rowOf M))) (f := fun i => M i (e M a'))
    have hrest : ∑ i ∈ Finset.univ \ Finset.univ.image (rowOf M), M i (e M a') ≤ 0 := by
      refine Finset.sum_nonpos (fun i hi => ?_)
      apply row_nonpos hM
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_image] at hi
      exact hi.2 ⟨a, Finset.mem_univ _, ha⟩
    have himg : ∑ i ∈ Finset.univ.image (rowOf M), M i (e M a') = ∑ a, MS M a a' := by
      rw [Finset.sum_image (fun a _ a' _ h => rowOf_injective M h)]; rfl
    have := hM.2 (e M a')
    linarith

lemma MS_diag {M : Matrix (Fin k) (Fin t) ℚ} (a : Fin (S M).card) : 0 < MS M a a :=
  (mem_S.1 (e M a).2).2

lemma nnz_MS_le (M : Matrix (Fin k) (Fin t) ℚ) : nnz (MS M) ≤ nnz M := by
  unfold nnz
  refine Finset.card_le_card_of_injOn (fun p => (rowOf M p.1, ((e M p.2 : S M) : Fin t)))
    (fun p hp => ?_) (fun p _ q _ h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact hp
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (rowOf_injective M h.1) ((e M).injective (Subtype.ext h.2))

lemma inf'_pos {n : ℕ} (b : Fin n → ℚ) (hb : ∀ i, 0 < b i) (H) :
    0 < Finset.univ.inf' H (fun i => (b i : ℝ)) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' H (fun i => (b i : ℝ))
  rw [hi]; exact_mod_cast hb i

lemma Bconst_pos {n : ℕ} (b : Fin n → ℚ) (hb : ∀ i, 0 < b i) (hn : 0 < n) : 0 < Bconst b hn := by
  unfold Bconst
  refine div_pos ?_ (inf'_pos b hb _)
  exact Finset.sum_pos (fun i _ => by exact_mod_cast hb i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma Bconst_le {M : Matrix (Fin k) (Fin t) ℚ} (b : Fin k → ℚ) (hb : ∀ i, 0 < b i) (hk : 0 < k)
    (hs : 0 < (S M).card) : Bconst (γS M b) hs ≤ Bconst b hk := by
  unfold Bconst
  have hsum : ∑ a, ((γS M b a : ℚ) : ℝ) ≤ ∑ i, (b i : ℝ) := by
    have : ∑ a, ((γS M b a : ℚ) : ℝ) = ∑ i ∈ Finset.univ.image (rowOf M), (b i : ℝ) := by
      rw [Finset.sum_image (fun a _ a' _ h => rowOf_injective M h)]; rfl
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by exact_mod_cast (hb i).le)
  have hmin : Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => (b i : ℝ)) ≤
      Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun a => ((γS M b a : ℚ) : ℝ)) :=
    Finset.le_inf' _ _ (fun a _ => Finset.inf'_le (fun i => (b i : ℝ)) (Finset.mem_univ _))
  have h1 := inf'_pos b hb ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact div_le_div₀ (Finset.sum_nonneg (fun i _ => by exact_mod_cast (hb i).le)) hsum h1 hmin

/-- Lift a matrix on the `S`-columns to all columns with zero columns outside `S`. -/
noncomputable def lift (M : Matrix (Fin k) (Fin t) ℚ) {l : ℕ} (A : Matrix (Fin l) (Fin (S M).card) ℚ) :
    Matrix (Fin l) (Fin t) ℚ :=
  fun r j => if h : j ∈ S M then A r ((e M).symm ⟨j, h⟩) else 0

lemma rowVal_lift (M : Matrix (Fin k) (Fin t) ℚ) {l : ℕ} (A : Matrix (Fin l) (Fin (S M).card) ℚ)
    (x : Fin t → ℝ) (r : Fin l) : rowVal (lift M A) x r = rowVal A (restr M x) r := by
  unfold rowVal
  rw [sum_reindex M]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [lift, restr, (e M a).2]
  · intro j hj; simp [lift, hj]

lemma lift_isM2 (M : Matrix (Fin k) (Fin t) ℚ) {l : ℕ} (A : Matrix (Fin l) (Fin (S M).card) ℚ)
    (hA : IsM2 A) : IsM2 (lift M A) := by
  intro r
  have key : ∀ j, lift M A r j ≠ 0 → ∃ h : j ∈ S M, lift M A r j = A r ((e M).symm ⟨j, h⟩) := by
    intro j hj
    by_cases h : j ∈ S M
    · exact ⟨h, by simp [lift, h]⟩
    · exact absurd (by simp [lift, h]) hj
  refine ⟨fun j j' hj hj' => ?_, fun j j' hj hj' => ?_⟩
  · obtain ⟨h1, e1⟩ := key j hj.ne'
    obtain ⟨h2, e2⟩ := key j' hj'.ne'
    rw [e1] at hj; rw [e2] at hj'
    have := (hA r).1 _ _ hj hj'
    exact congrArg Subtype.val ((e M).symm.injective this)
  · obtain ⟨h1, e1⟩ := key j hj.ne
    obtain ⟨h2, e2⟩ := key j' hj'.ne
    rw [e1] at hj; rw [e2] at hj'
    have := (hA r).2 _ _ hj hj'
    exact congrArg Subtype.val ((e M).symm.injective this)

lemma mem_poly_lift (M : Matrix (Fin k) (Fin t) ℚ) {l : ℕ} (A : Matrix (Fin l) (Fin (S M).card) ℚ)
    (c : Fin l → ℚ) {x : Fin t → ℝ} (hx : ∀ j, 0 ≤ x j) :
    x ∈ polyhedron (lift M A) c ↔ restr M x ∈ polyhedron A c := by
  constructor
  · rintro ⟨-, hr⟩
    exact ⟨fun a => hx _, fun r => by rw [← rowVal_lift]; exact hr r⟩
  · rintro ⟨-, hr⟩
    exact ⟨hx, fun r => by rw [rowVal_lift]; exact hr r⟩

lemma smul_mem_poly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (c : Fin m → ℚ) (hc : ∀ i, 0 < c i)
    {y : Fin n → ℝ} (hy : y ∈ polyhedron A c) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α • y ∈ polyhedron A c := by
  refine ⟨fun j => mul_nonneg h0 (hy.1 j), fun r => ?_⟩
  have hrv : rowVal A (α • y) r = α * rowVal A y r := by
    unfold rowVal; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hrv]
  have hcr : (0 : ℝ) < c r := by exact_mod_cast hc r
  have := hy.2 r
  nlinarith

theorem main {k t : ℕ} (hk : 0 < k) (M : Matrix (Fin k) (Fin t) ℚ) (hM : IsZPlus M)
    (b : Fin k → ℚ) (hb : ∀ i, 0 < b i) :
    ∃ (l' : ℕ) (Mbar : Matrix (Fin l') (Fin t) ℚ) (bbar : Fin l' → ℚ),
      l' ≤ nnz M ∧ IsM2 Mbar ∧
      polyhedron M b ⊆ polyhedron Mbar bbar ∧
      polyhedron Mbar bbar ⊆ scale (Bconst b hk ^ 2) (polyhedron M b) := by
  have hB := Bconst_pos b hb hk
  set B := Bconst b hk with hBdef
  have hγ : ∀ a, 0 < γS M b a := fun a => hb _
  by_cases hs : 0 < (S M).card
  · obtain ⟨l', A, c, hl, hA, h1, h2⟩ :=
      theorem_6_4_square hs (MS M) (MS_isZPlus hM) MS_diag (γS M b) hγ
    refine ⟨l', lift M A, c, hl.trans (nnz_MS_le M), lift_isM2 M A hA, ?_, ?_⟩
    · intro x hx
      exact (mem_poly_lift M A c hx.1).2 (h1 ((mem_poly_iff hM b hb hx.1).1 hx))
    · intro x hx
      have hx0 := hx.1
      obtain ⟨y', hy', hyx⟩ := h2 ((mem_poly_lift M A c hx0).1 hx)
      have hB' := Bconst_pos (γS M b) hγ hs
      set B' := Bconst (γS M b) hs
      have hBB : B' ≤ B := Bconst_le b hb hk hs
      set α := B' ^ 2 / B ^ 2 with hα
      have hB2 : 0 < B ^ 2 := by positivity
      have hα0 : 0 ≤ α := by positivity
      have hα1 : α ≤ 1 := by
        rw [hα, div_le_one hB2]; exact pow_le_pow_left₀ hB'.le hBB 2
      let y : Fin t → ℝ := fun j =>
        if h : j ∈ S M then α * y' ((e M).symm ⟨j, h⟩) else x j / B ^ 2
      have hy0 : ∀ j, 0 ≤ y j := by
        intro j
        by_cases h : j ∈ S M
        · simp only [y, h, dif_pos]; exact mul_nonneg hα0 (hy'.1 _)
        · simp only [y, h, dif_neg, not_false_eq_true]; exact div_nonneg (hx0 j) hB2.le
      have hry : restr M y = α • y' := by
        funext a
        simp [restr, y, (e M a).2]
      refine ⟨y, (mem_poly_iff hM b hb hy0).2 ?_, ?_⟩
      · rw [hry]; exact smul_mem_poly _ _ hγ hy' hα0 hα1
      · funext j
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases h : j ∈ S M
        · simp only [y, h, dif_pos]
          have hxj : x j = B' ^ 2 * y' ((e M).symm ⟨j, h⟩) := by
            have := congrFun hyx ((e M).symm ⟨j, h⟩)
            simp only [Pi.smul_apply, smul_eq_mul, restr, Equiv.apply_symm_apply] at this
            exact this.symm
          rw [hxj, hα]; field_simp
        · simp only [y, h, dif_neg, not_false_eq_true]; field_simp
  · have hs0 : (S M).card = 0 := by omega
    refine ⟨0, 0, 0, Nat.zero_le _, fun r => r.elim0, fun x hx => ⟨hx.1, fun r => r.elim0⟩,
      fun x hx => ?_⟩
    have hB2 : 0 < B ^ 2 := by positivity
    have hy0 : ∀ j, 0 ≤ (B ^ 2)⁻¹ * x j := fun j => mul_nonneg (inv_nonneg.2 hB2.le) (hx.1 j)
    refine ⟨(B ^ 2)⁻¹ • x, (mem_poly_iff hM b hb hy0).2 ⟨fun a => ?_, fun a => ?_⟩, ?_⟩
    · exact absurd a.isLt (by omega)
    · exact absurd a.isLt (by omega)
    · show B ^ 2 • ((B ^ 2)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hB2.ne', one_smul]

end

end RootAux
end LinExchangeSP.ZPlus

theorem solution {k t : ℕ} (hk : 0 < k) (M : Matrix (Fin k) (Fin t) ℚ)
    (hM : LinExchangeSP.ZPlus.IsZPlus M)
    (b : Fin k → ℚ) (hb : ∀ i, 0 < b i) :
    ∃ (l' : ℕ) (Mbar : Matrix (Fin l') (Fin t) ℚ) (bbar : Fin l' → ℚ),
      l' ≤ LinExchangeSP.ZPlus.nnz M ∧ LinExchangeSP.ZPlus.IsM2 Mbar ∧
      LinExchangeSP.ZPlus.polyhedron M b ⊆ LinExchangeSP.ZPlus.polyhedron Mbar bbar ∧
      LinExchangeSP.ZPlus.polyhedron Mbar bbar ⊆
        LinExchangeSP.ZPlus.scale (LinExchangeSP.ZPlus.Bconst b hk ^ 2)
          (LinExchangeSP.ZPlus.polyhedron M b) :=
  LinExchangeSP.ZPlus.RootAux.main hk M hM b hb
