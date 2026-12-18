-- Prove2me | solution 1 for Cao2026.thm31
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:51:50.161485+00:00
-- url     : https://prove2.me/submissions/899e65a5-8430-4637-bf28-280738a0f580

import Theorems.hex_08.hex_75.Thm_Cao2026_trace_pow_of_charpoly

open Cao2026 Polynomial Matrix Finset

private lemma two_positions {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (x y : ℝ) (h : x ::ₘ y ::ₘ 0 ≤ univ.val.map f) :
    ∃ i j, i ≠ j ∧ f i = x ∧ f j = y := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp (Multiset.mem_of_le h (by simp : x ∈ x ::ₘ y ::ₘ 0))
  rw [← insert_erase (mem_univ i), insert_val_of_notMem (notMem_erase _ _),
    Multiset.map_cons, hi, Multiset.cons_le_cons_iff] at h
  obtain ⟨j, hj, hj'⟩ := Multiset.mem_map.mp (Multiset.mem_of_le h (by simp : y ∈ y ::ₘ 0))
  exact ⟨i, j, (mem_erase.mp hj).1.symm, hi, hj'⟩

private lemma lower_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hs : M.IsSymm) (m : ℝ) (hm : ∀ x ∈ M.charpoly.roots, m ≤ x) :
    (M - m • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let N := M - m • (1 : Matrix ι ι ℝ)
  have hn : N.IsHermitian := isHermitian_iff_isSymm.mpr (hs.sub (isSymm_one.smul m))
  apply hn.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let t := hn.eigenvalues i
  let v : ι → ℝ := ⇑(hn.eigenvectorBasis i)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hn.eigenvectorBasis.orthonormal.ne_zero i)
  have he : (M - m • (1 : Matrix ι ι ℝ)) *ᵥ v = t • v := hn.mulVec_eigenvectorBasis i
  rw [sub_mulVec, smul_mulVec, one_mulVec] at he
  have hr : t + m ∈ M.charpoly.roots := by
    rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, ← M.charpoly_toLin',
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    change M *ᵥ v = (t + m) • v
    rw [add_smul]; exact sub_eq_iff_eq_add.mp he
  change 0 ≤ t
  linarith [hm _ hr]

private noncomputable def pos (v : Fin 5 → ℝ) : Finset (Fin 5) := univ.filter (fun i => 0 < v i)

private lemma share {s t : Finset (Fin 5)} (hs : 2 < s.card) (ht : 2 < t.card) :
    ∃ i, i ∈ s ∧ i ∈ t := by
  by_contra! h
  have d : Disjoint s t := Finset.disjoint_left.mpr h
  have b := card_le_univ (s ∪ t)
  rw [card_union_of_disjoint d, Fintype.card_fin] at b
  omega

private lemma sparse {M : Matrix (Fin 5) (Fin 5) ℝ} {a b : ℝ} (ha : b ≤ a)
    {v w : Fin 5 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (ev : M *ᵥ v = a • v)
    (ew : M *ᵥ w = b • w) (orth : v ⬝ᵥ w = 0) :
    ∃ c : ℝ, b ≤ c ∧ ∃ x : Fin 5 → ℝ, M *ᵥ x = c • x ∧ (pos x).Nonempty ∧ (pos x).card ≤ 2 := by
  by_contra! bad
  have orient (c : ℝ) (hc : b ≤ c) (x : Fin 5 → ℝ) (hx : x ≠ 0) (ex : M *ᵥ x = c • x) :
      ∃ y : Fin 5 → ℝ, (y = x ∨ y = -x) ∧ (∀ i, 0 ≤ y i) ∧ 2 < (pos y).card := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have neg (u : Fin 5 → ℝ) (hu : M *ᵥ u = c • u) : M *ᵥ (-u) = c • (-u) := by
      rw [mulVec_neg, hu, smul_neg]
    obtain ⟨y, hy, ey, hpos⟩ : ∃ y : Fin 5 → ℝ, (y = x ∨ y = -x) ∧ M *ᵥ y = c • y ∧ 0 < y i := by
      rcases lt_or_gt_of_ne (show x i ≠ 0 from hi) with h | h
      · exact ⟨-x, .inr rfl, neg x ex, neg_pos.mpr h⟩
      · exact ⟨x, .inl rfl, ex, h⟩
    have big := bad c hc y ey ⟨i, by simp [pos, hpos]⟩
    refine ⟨y, hy, ?_, big⟩
    intro j
    by_contra! hj
    have big' := bad c hc (-y) (neg y ey) ⟨j, by simp [pos, hj]⟩
    obtain ⟨k, hk, hk'⟩ := share big big'
    simp [pos] at hk hk'
    linarith
  obtain ⟨x, hx, nx, sx⟩ := orient a ha v hv ev
  obtain ⟨y, hy, ny, sy⟩ := orient b le_rfl w hw ew
  have hxy : x ⬝ᵥ y = 0 := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [orth]
  obtain ⟨i, hi, hj⟩ := share sx sy
  have hp : 0 < x i * y i := mul_pos (mem_filter.mp hi).2 (mem_filter.mp hj).2
  exact hp.ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (nx k) (ny k))).mp
    hxy i (mem_univ _))

private lemma two_coordinates {M : Matrix (Fin 5) (Fin 5) ℝ} (hn : ∀ i j, 0 ≤ M i j)
    {m c : ℝ} (hm : (M - m • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (v : Fin 5 → ℝ) (he : M *ᵥ v = c • v) (hv : (pos v).Nonempty) (hs : (pos v).card ≤ 2) :
    c + m ≤ M.trace := by
  obtain ⟨s, hsub, _, hc⟩ := exists_subsuperset_card_eq (subset_univ (pos v)) hs (by simp)
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hc
  let u := fun k => max (v k) 0
  have nu (k) : 0 ≤ u k := le_max_right _ _
  have row (k) : c * u k ≤ M k i * u i + M k j * u j := by
    by_cases h : v k ≤ 0
    · rw [show u k = 0 from max_eq_right h, mul_zero]
      exact add_nonneg (mul_nonneg (hn _ _) (nu _)) (mul_nonneg (hn _ _) (nu _))
    have e : ∑ l, M k l * v l = c * v k := congrFun he k
    rw [show u k = v k from max_eq_left (le_of_not_ge h), ← e]
    calc
      _ ≤ ∑ l, M k l * u l := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hn k l)
      _ = ∑ l ∈ ({i,j} : Finset (Fin 5)), M k l * u l := by
        apply (sum_subset (subset_univ _) _).symm
        intro l _ hl
        have hvl : v l ≤ 0 := le_of_not_gt (fun h' => hl (hsub (by simp [pos, h'])))
        simp [u, max_eq_right hvl]
      _ = _ := by simp [hij]
  have nz : 0 < u i ^ 2 + u j ^ 2 := by
    obtain ⟨k, hk⟩ := hv
    have h : 0 < u k := lt_of_lt_of_le (mem_filter.mp hk).2 (le_max_left _ _)
    rcases mem_insert.mp (hsub hk) with rfl | hkj
    · positivity
    · obtain rfl := mem_singleton.mp hkj
      positivity
  have tr : M i i + M j j ≤ M.trace := by
    have t := sum_le_univ_sum_of_nonneg (s := {i,j}) (f := fun k => M k k) (fun k => hn k k)
    simpa [Matrix.trace, hij] using t
  have q := hm.dotProduct_mulVec_nonneg (Pi.single i (u j) - Pi.single j (u i))
  simp [mulVec_sub, sub_dotProduct, single_dotProduct, one_apply, hij, hij.symm] at q
  apply le_trans _ tr
  apply le_of_mul_le_mul_right _ nz
  linarith only [q, mul_le_mul_of_nonneg_right (row i) (nu i), mul_le_mul_of_nonneg_right (row j) (nu j)]

theorem solution (M : Matrix (Fin 5) (Fin 5) ℝ) (Λ : Fin 5 → ℝ) (hnn : ∀ i j, 0 ≤ M i j)
    (hsym : M.IsSymm) (hM : M.charpoly = ∏ i, (X - C (Λ i))) (hanti : Antitone Λ) :
    0 ≤ Λ 0 + Λ 2 + Λ 3 := by
  have h := isHermitian_iff_isSymm.mpr hsym
  have hr : M.charpoly.roots = univ.val.map Λ := by
    rw [hM, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have low := lower_bound hsym (Λ 4) (by
    intro x hx
    rw [hr] at hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hanti (by omega))
  have he : M.charpoly.roots = univ.val.map h.eigenvalues := by
    simpa using h.roots_charpoly_eq_eigenvalues
  have hp : Λ 0 ::ₘ Λ 1 ::ₘ 0 ≤ univ.val.map h.eigenvalues := by
    rw [← he, hr, Fin.univ_val_map]
    change Λ 0 ::ₘ Λ 1 ::ₘ 0 ≤ Λ 0 ::ₘ Λ 1 ::ₘ Λ 2 ::ₘ Λ 3 ::ₘ Λ 4 ::ₘ 0
    rw [Multiset.cons_le_cons_iff, Multiset.cons_le_cons_iff]
    exact Multiset.zero_le _
  obtain ⟨i, j, hij, hi, hj⟩ := two_positions _ _ _ hp
  have hn (k) : (⇑(h.eigenvectorBasis k) : Fin 5 → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero k)
  have ei := h.mulVec_eigenvectorBasis i
  have ej := h.mulVec_eigenvectorBasis j
  rw [hi] at ei
  rw [hj] at ej
  have ho := h.eigenvectorBasis.orthonormal.inner_eq_zero hij.symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at ho
  obtain ⟨c, hc, v, ev, hv, hs⟩ := sparse (hanti (show (0 : Fin 5) ≤ 1 by decide)) (hn i) (hn j) ei ej ho
  have t := trace_pow_of_charpoly hsym hM 1
  simp [Fin.sum_univ_succ] at t
  linarith [two_coordinates hnn low v ev hv hs]
