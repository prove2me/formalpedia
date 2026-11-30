-- Prove2me | solution 1 for CatalyticMatching.General.deficiency_case_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:39:33.8844+00:00
-- url     : https://prove2.me/submissions/cfd16125-5179-4bb7-a2f8-9150a991e524

import Definitions.hex_ff.hex_b9.Def_CatalyticMatching_General_Tutte

namespace MSAux
open Matrix Module

variable {n : ℕ}


def Skew (A : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ i j, A j i = -A i j

lemma Skew.diag {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (i : Fin n) : A i i = 0 := by
  have := h i i; linarith

lemma Skew.transpose_eq {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) : Aᵀ = -A := by
  ext i j; simp [h j i]

lemma Skew.vecMul {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (x : Fin n → ℚ) :
    x ᵥ* A = -(A *ᵥ x) := by
  rw [← Matrix.mulVec_transpose, h.transpose_eq, Matrix.neg_mulVec]

lemma Skew.dot {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (x y : Fin n → ℚ) :
    x ⬝ᵥ (A *ᵥ y) = -(y ⬝ᵥ (A *ᵥ x)) := by
  rw [Matrix.dotProduct_mulVec, h.vecMul, neg_dotProduct, dotProduct_comm]

lemma Skew.dot_self {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (x : Fin n → ℚ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have := h.dot x x; linarith

lemma Skew.dot_ker {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) {k : Fin n → ℚ}
    (hk : A *ᵥ k = 0) (x : Fin n → ℚ) : k ⬝ᵥ (A *ᵥ x) = 0 := by
  rw [h.dot, hk, dotProduct_zero, neg_zero]

lemma rank_add_ker (A : Matrix (Fin n) (Fin n) ℚ) :
    A.rank + finrank ℚ (LinearMap.ker A.mulVecLin) = n := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simpa [Matrix.rank] using this

lemma mem_ker {A : Matrix (Fin n) (Fin n) ℚ} {v : Fin n → ℚ} :
    v ∈ LinearMap.ker A.mulVecLin ↔ A *ᵥ v = 0 := by
  simp [LinearMap.mem_ker]

lemma mem_ker_proj {v : Fin n → ℚ} {i : Fin n} :
    v ∈ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i) ↔ v i = 0 := by
  simp [LinearMap.mem_ker]


lemma exists_mulVec_eq {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) (g : Fin n → ℚ)
    (hg : ∀ k, A *ᵥ k = 0 → g ⬝ᵥ k = 0) : ∃ h, A *ᵥ h = g := by
  classical
  have hmem : dotProductEquiv ℚ (Fin n) g ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro k hk
    simpa using hg k (mem_ker.1 hk)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  set c := (dotProductEquiv ℚ (Fin n)).symm ψ with hc
  have hψc : ψ = dotProductEquiv ℚ (Fin n) c := by simp [hc]
  refine ⟨-c, ?_⟩
  ext i
  have h1 := LinearMap.congr_fun hψ (Pi.single i 1)
  rw [hψc] at h1
  simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, dotProductEquiv_apply_apply] at h1
  rw [hA.dot] at h1
  simp only [dotProduct_single, mul_one, single_dotProduct, one_mul] at h1
  simp [Matrix.mulVec_neg, ← h1]

lemma finrank_le_inf_ker_add_one (K : Submodule ℚ (Fin n → ℚ)) (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) :
    finrank ℚ K ≤ finrank ℚ ↥(K ⊓ LinearMap.ker f) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker f)
  have h2 := Submodule.finrank_le (K ⊔ LinearMap.ker f)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 := Submodule.finrank_le (LinearMap.range f)
  simp only [Module.finrank_fin_fun, Module.finrank_self] at h2 h3 h4
  omega



def pertM (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (d : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun p q => A p q + (if p = i ∧ q = j then d else 0) - (if p = j ∧ q = i then d else 0)

lemma pertM_mulVec (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (d : ℚ) (v : Fin n → ℚ)
    (p : Fin n) : (pertM A i j d *ᵥ v) p =
      (A *ᵥ v) p + (if p = i then d * v j else 0) - (if p = j then d * v i else 0) := by
  simp only [mulVec, dotProduct, pertM, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  · congr 1
    by_cases hp : p = i <;> simp [hp]
  · by_cases hp : p = j <;> simp [hp]

lemma pertM_skew {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) (i j : Fin n) (d : ℚ) :
    Skew (pertM A i j d) := by
  intro p q
  simp only [pertM, hA p q]
  have e1 : (q = i ∧ p = j) ↔ (p = j ∧ q = i) := and_comm
  have e2 : (q = j ∧ p = i) ↔ (p = i ∧ q = j) := and_comm
  simp only [e1, e2]
  ring

lemma pertM_swap (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (d : ℚ) :
    pertM A j i d = pertM A i j (-d) := by
  ext p q; simp only [pertM]; split_ifs <;> ring

lemma pertM_zero (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : pertM A i j 0 = A := by
  ext p q; simp [pertM]


lemma pert_pair {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    {k v : Fin n → ℚ} (hk : A *ᵥ k = 0) (hv : pertM A i j d *ᵥ v = 0) :
    d * (k i * v j - k j * v i) = 0 := by
  have h0 := hA.dot_ker hk v
  have hAv : ∀ p, (A *ᵥ v) p = -(if p = i then d * v j else 0) + (if p = j then d * v i else 0) := by
    intro p
    have := congrFun hv p
    rw [pertM_mulVec] at this
    simp only [Pi.zero_apply] at this
    linarith
  simp only [dotProduct, hAv, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
  linarith

lemma pert_ker_of {A : Matrix (Fin n) (Fin n) ℚ} {i j : Fin n} {d : ℚ} {v : Fin n → ℚ}
    (hv : A *ᵥ v = 0) (hi : v i = 0) (hj : v j = 0) : pertM A i j d *ᵥ v = 0 := by
  ext p; rw [pertM_mulVec, hv]; simp [hi, hj]

lemma ker_of_pert {A : Matrix (Fin n) (Fin n) ℚ} {i j : Fin n} {d : ℚ} {v : Fin n → ℚ}
    (hv : pertM A i j d *ᵥ v = 0) (hi : v i = 0) (hj : v j = 0) : A *ᵥ v = 0 := by
  ext p; have := congrFun hv p; rw [pertM_mulVec] at this; simpa [hi, hj] using this



lemma exists_nonsing_principal {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) :
    ∃ X : Finset (Fin n), X.card = A.rank ∧
      (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det ≠ 0 := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℚ)
    (v := fun j : Fin n => Aᵀ j) (s := ∅) (t := Set.univ) (linearIndepOn_empty _ _)
    (Set.empty_subset _)
  set X : Finset (Fin n) := b.toFinset with hX
  set e := X.orderEmbOfFin rfl with he
  set u : Fin X.card → (Fin n → ℚ) := fun k => Aᵀ (e k) with hu
  have hmemX : ∀ k, e k ∈ b := by
    intro k; exact Set.mem_toFinset.1 (Finset.orderEmbOfFin_mem X rfl k)
  have hliu : LinearIndependent ℚ u := by
    have := LinearIndependent.comp hli (fun k => (⟨e k, hmemX k⟩ : b)) (by
      intro k l hkl; simpa using congrArg Subtype.val hkl)
    exact this
  have hrange : Set.range u = (fun j : Fin n => Aᵀ j) '' b := by
    have h1 : Set.range e = (X : Set (Fin n)) := Finset.range_orderEmbOfFin X rfl
    have h2 : (X : Set (Fin n)) = b := by simp [hX]
    ext z; constructor
    · rintro ⟨k, rfl⟩; exact ⟨e k, hmemX k, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have : t ∈ Set.range e := by rw [h1, h2]; exact ht
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, rfl⟩
  have hspan' : ∀ t, Aᵀ t ∈ Submodule.span ℚ (Set.range u) := by
    intro t; rw [hrange]; exact hspan ⟨t, Set.mem_univ _, rfl⟩
  refine ⟨X, ?_, ?_⟩
  · have hsp : Submodule.span ℚ (Set.range u) = Submodule.span ℚ (Set.range (fun j => Aᵀ j)) := by
      apply le_antisymm
      · apply Submodule.span_mono; rintro _ ⟨k, rfl⟩; exact ⟨e k, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hspan' t
    have := finrank_span_eq_card hliu
    rw [hsp, Fintype.card_fin] at this
    rw [Matrix.rank, Matrix.range_mulVecLin]
    exact this.symm
  · intro hdet
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
    apply hw0
    have hSw : ∀ m, ∑ k, A (e m) (e k) * w k = 0 := by
      intro m; have := congrFun hw m; simpa [mulVec, dotProduct] using this
    have hz : ∑ k, w k • u k = 0 := by
      ext t
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hspan' t)
      have hrow : ∀ k, A t (e k) = -∑ m, c m * A (e k) (e m) := by
        intro k
        have := congrFun hc (e k)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply] at this
        rw [this, hA t (e k)]; ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply, Pi.zero_apply]
      calc ∑ k, w k * A t (e k) = -∑ m, c m * ∑ k, w k * A (e k) (e m) := by
            simp only [hrow, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl
            intro k _; ring
        _ = 0 := by
            have : ∀ m, ∑ k, w k * A (e k) (e m) = 0 := by
              intro m
              have h := hSw m
              have : ∑ k, w k * A (e k) (e m) = -∑ k, A (e m) (e k) * w k := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
                rw [hA (e m) (e k)]; ring
              rw [this, h, neg_zero]
            simp [this]
    exact funext (Fintype.linearIndependent_iff.1 hliu w hz)

lemma rank_even {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) : Even A.rank := by
  obtain ⟨X, hX, hdet⟩ := exists_nonsing_principal hA
  set S := A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k) with hSdef
  have hS : Sᵀ = -S := by
    ext i j; simp only [S, transpose_apply, submatrix_apply]; exact hA _ _
  have h1 : S.det = (-1) ^ X.card * S.det := by
    have := det_neg S; rw [Fintype.card_fin] at this; rw [← this, ← hS, det_transpose]
  by_contra hodd
  rw [← hX, Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h1
  apply hdet; linarith


def zrc (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i = u ∨ j = u then 0 else A i j

open Classical in
noncomputable def defi (A : Matrix (Fin n) (Fin n) ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (zrc A u).rank = A.rank)


lemma zrc_mulVec (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) (x : Fin n → ℚ) (p : Fin n) :
    (zrc A u *ᵥ x) p = if p = u then 0 else (A *ᵥ (x - x u • Pi.single u 1)) p := by
  by_cases hp : p = u
  · simp [zrc, mulVec, dotProduct, hp]
  · simp only [zrc, mulVec, dotProduct, hp, if_false, false_or]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q = u
    · subst hq; simp
    · simp [hq]

lemma zrc_eq_mul (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) :
    zrc A u = diagonal (fun t => if t = u then (0:ℚ) else 1) * A *
      diagonal (fun t => if t = u then (0:ℚ) else 1) := by
  ext p q
  rw [mul_diagonal, diagonal_mul]
  by_cases hp : p = u <;> by_cases hq : q = u <;> simp [zrc, hp, hq]

lemma rank_zrc_le (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) : (zrc A u).rank ≤ A.rank := by
  rw [zrc_eq_mul]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

lemma mem_defi_iff {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) (u : Fin n) :
    u ∈ defi A ↔ ∃ k, A *ᵥ k = 0 ∧ k u ≠ 0 := by
  classical
  have hdef : u ∈ defi A ↔ (zrc A u).rank = A.rank := by
    unfold defi; simp
  rw [hdef]
  have hZ := rank_add_ker (zrc A u)
  have hK := rank_add_ker A
  constructor
  · intro heq
    by_contra hno
    push Not at hno
    have hlt : LinearMap.ker A.mulVecLin < LinearMap.ker (zrc A u).mulVecLin := by
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨fun k hk => ?_, Pi.single u 1, ?_, ?_⟩
      · rw [mem_ker] at hk ⊢
        have hku := hno k hk
        ext p; rw [zrc_mulVec]; simp [hku, hk]
      · rw [mem_ker]; ext p; rw [zrc_mulVec]; simp
      · rw [mem_ker]; intro h; have := hno _ h; simp at this
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · rintro ⟨k0, hk0, hk0u⟩
    apply le_antisymm (rank_zrc_le A u)
    let f : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      LinearMap.id - (LinearMap.proj u).smulRight (Pi.single u 1) +
        (LinearMap.proj u).smulRight ((k0 u)⁻¹ • k0)
    have hf : ∀ x, f x = x - x u • Pi.single u 1 + x u • ((k0 u)⁻¹ • k0) := by
      intro x; simp [f]
    have hfinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rw [hf] at hx
      have hxu : x u = 0 := by
        have := congrFun hx u
        simpa [hk0u] using this
      simpa [hxu] using hx
    have hmap : ∀ x ∈ LinearMap.ker (zrc A u).mulVecLin, f x ∈ LinearMap.ker A.mulVecLin := by
      intro x hx
      rw [mem_ker] at hx ⊢
      have hw : ∀ p, p ≠ u → (A *ᵥ (x - x u • Pi.single u 1)) p = 0 := by
        intro p hp; have := congrFun hx p; rw [zrc_mulVec] at this; simpa [hp] using this
      have hpair := hA.dot_ker hk0 (x - x u • Pi.single u 1)
      have hwu : (A *ᵥ (x - x u • Pi.single u 1)) u = 0 := by
        rw [dotProduct, Finset.sum_eq_single u] at hpair
        · exact (mul_eq_zero.1 hpair).resolve_left hk0u
        · intro p _ hp; rw [hw p hp, mul_zero]
        · simp
      have hAw : A *ᵥ (x - x u • Pi.single u 1) = 0 := by
        ext p; by_cases hp : p = u
        · subst hp; exact hwu
        · exact hw p hp
      rw [hf, Matrix.mulVec_add, hAw, Matrix.mulVec_smul, Matrix.mulVec_smul, hk0]; simp
    let g : LinearMap.ker (zrc A u).mulVecLin →ₗ[ℚ] LinearMap.ker A.mulVecLin :=
      LinearMap.codRestrict _ (f ∘ₗ (LinearMap.ker (zrc A u).mulVecLin).subtype)
        (fun x => hmap x x.2)
    have hginj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      apply hfinj
      exact congrArg Subtype.val hxy
    have := LinearMap.finrank_le_finrank_of_injective hginj
    omega





lemma pert_ker_nonprop {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    (hd : d ≠ 0) {k k' : Fin n → ℚ} (hk : A *ᵥ k = 0) (hk' : A *ᵥ k' = 0)
    (hkk : k i * k' j ≠ k j * k' i) {v : Fin n → ℚ} (hv : pertM A i j d *ᵥ v = 0) :
    v i = 0 ∧ v j = 0 ∧ A *ᵥ v = 0 := by
  have h1 := (mul_eq_zero.1 (pert_pair hA hk hv)).resolve_left hd
  have h2 := (mul_eq_zero.1 (pert_pair hA hk' hv)).resolve_left hd
  have hne : k i * k' j - k j * k' i ≠ 0 := sub_ne_zero.2 hkk
  have hvi : v i = 0 := by
    have : (k i * k' j - k j * k' i) * v i = 0 := by linear_combination (k' i) * h1 - (k i) * h2
    exact (mul_eq_zero.1 this).resolve_left hne
  have hvj : v j = 0 := by
    have : (k i * k' j - k j * k' i) * v j = 0 := by linear_combination (k' j) * h1 - (k j) * h2
    exact (mul_eq_zero.1 this).resolve_left hne
  exact ⟨hvi, hvj, ker_of_pert hv hvi hvj⟩

lemma rank_pert_eq_add_two {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    (hd : d ≠ 0) {k k' : Fin n → ℚ} (hk : A *ᵥ k = 0) (hk' : A *ᵥ k' = 0)
    (hkk : k i * k' j ≠ k j * k' i) : (pertM A i j d).rank = A.rank + 2 := by
  have heq : (LinearMap.ker (Matrix.mulVecLin (pertM A i j d))) = ((LinearMap.ker (Matrix.mulVecLin A)) ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i)) ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) j) := by
    ext v
    simp only [Submodule.mem_inf, mem_ker, mem_ker_proj]
    constructor
    · intro hv
      obtain ⟨h1, h2, h3⟩ := pert_ker_nonprop hA hd hk hk' hkk hv
      exact ⟨⟨h3, h1⟩, h2⟩
    · rintro ⟨⟨h3, h1⟩, h2⟩; exact pert_ker_of h3 h1 h2
  have l1 := finrank_le_inf_ker_add_one (LinearMap.ker (Matrix.mulVecLin A)) (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i)
  have l2 := finrank_le_inf_ker_add_one ((LinearMap.ker (Matrix.mulVecLin A)) ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i)) (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) j)
  have s1 : (LinearMap.ker (Matrix.mulVecLin A)) ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i) < (LinearMap.ker (Matrix.mulVecLin A)) := by
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨inf_le_left, ?_⟩
    by_cases hki : k i = 0
    · refine ⟨k', mem_ker.2 hk', fun h => ?_⟩
      have : k' i = 0 := mem_ker_proj.1 (Submodule.mem_inf.1 h).2
      apply hkk; rw [hki, this]; ring
    · exact ⟨k, mem_ker.2 hk, fun h => hki (mem_ker_proj.1 (Submodule.mem_inf.1 h).2)⟩
  have s2 : ((LinearMap.ker (Matrix.mulVecLin A)) ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i)) ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) j) <
      (LinearMap.ker (Matrix.mulVecLin A)) ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i) := by
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨inf_le_left, k' i • k - k i • k', ?_, ?_⟩
    · simp only [Submodule.mem_inf, mem_ker, mem_ker_proj]
      refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hk, hk']; simp, ?_⟩
      simp; ring
    · intro h
      have : (k' i • k - k i • k') j = 0 := mem_ker_proj.1 (Submodule.mem_inf.1 h).2
      simp at this
      apply hkk; linarith
  have f1 := Submodule.finrank_lt_finrank_of_lt s1
  have f2 := Submodule.finrank_lt_finrank_of_lt s2
  have r1 := rank_add_ker A
  have r2 := rank_add_ker (pertM A i j d)
  rw [heq] at r2
  omega

lemma rank_pert_gt {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    (hd : d ≠ 0) {k k' : Fin n → ℚ} (hk : A *ᵥ k = 0) (hk' : A *ᵥ k' = 0)
    (hkk : k i * k' j ≠ k j * k' i) : A.rank < (pertM A i j d).rank := by
  rw [rank_pert_eq_add_two hA hd hk hk' hkk]; omega


lemma rank_pert_le {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} (d : ℚ)
    (hprop : ∀ k k' : Fin n → ℚ, A *ᵥ k = 0 → A *ᵥ k' = 0 → k i * k' j = k j * k' i) :
    (pertM A i j d).rank ≤ A.rank := by
  have hsub : ∃ f : (Fin n → ℚ) →ₗ[ℚ] ℚ, (LinearMap.ker (Matrix.mulVecLin A)) ⊓ LinearMap.ker f ≤ (LinearMap.ker (Matrix.mulVecLin (pertM A i j d))) := by
    by_cases hex : ∃ k0, A *ᵥ k0 = 0 ∧ k0 i ≠ 0
    · obtain ⟨k0, hk0, hk0i⟩ := hex
      refine ⟨LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i, fun v hv => ?_⟩
      simp only [Submodule.mem_inf, mem_ker, mem_ker_proj] at hv ⊢
      have := hprop k0 v hk0 hv.1
      rw [hv.2, mul_zero] at this
      have hvj : v j = 0 := (mul_eq_zero.1 this).resolve_left hk0i
      exact pert_ker_of hv.1 hv.2 hvj
    · push Not at hex
      refine ⟨LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) j, fun v hv => ?_⟩
      simp only [Submodule.mem_inf, mem_ker, mem_ker_proj] at hv ⊢
      exact pert_ker_of hv.1 (hex v hv.1) hv.2
  obtain ⟨f, hf⟩ := hsub
  have l1 := finrank_le_inf_ker_add_one (LinearMap.ker (Matrix.mulVecLin A)) f
  have l2 := Submodule.finrank_mono hf
  have r1 := rank_add_ker A
  have r2 := rank_add_ker (pertM A i j d)
  obtain ⟨r, hr⟩ := rank_even hA
  obtain ⟨r', hr'⟩ := rank_even (pertM_skew hA i j d)
  omega


end MSAux
namespace MSAux
open Matrix Module CatalyticMatching.General

variable {n : ℕ}

theorem tutte_skew (G : SimpleGraph (Fin n)) (a : G.edgeSet → ℚ) : Skew (tutteEval G a) := by
  intro p q
  unfold tutteEval
  by_cases hpq : G.Adj p q
  · have hqp : G.Adj q p := hpq.symm
    have hne : p ≠ q := G.ne_of_adj hpq
    have hs : s(q, p) = s(p, q) := Sym2.eq_swap
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hpq, hqp, h, not_lt.2 h.le, hs]
    · simp [hpq, hqp, h, not_lt.2 h.le, hs]
  · have hqp : ¬ G.Adj q p := fun h => hpq h.symm
    simp [hpq, hqp]

theorem exists_ij (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    ∃ i j : Fin n, ∃ (hij : i < j) (hadj : G.Adj i j), e = ⟨s(i, j), G.mem_edgeSet.2 hadj⟩ := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := G.mem_edgeSet.1 hz
    rcases lt_or_gt_of_ne (G.ne_of_adj hxy) with h | h
    · exact ⟨x, y, h, hxy, rfl⟩
    · refine ⟨y, x, h, hxy.symm, ?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap

theorem tutte_update (G : SimpleGraph (Fin n)) {_inst : DecidableEq G.edgeSet} (a : G.edgeSet → ℚ) {i j : Fin n} (hij : i < j)
    (hadj : G.Adj i j) (c : ℚ) :
    tutteEval G (Function.update a ⟨s(i, j), G.mem_edgeSet.2 hadj⟩ c) =
      pertM (tutteEval G a) i j (c - a ⟨s(i, j), G.mem_edgeSet.2 hadj⟩) := by
  ext p q
  simp only [tutteEval, pertM]
  by_cases h1 : p = i ∧ q = j
  · obtain ⟨rfl, rfl⟩ := h1
    have h2 : ¬ (p = q ∧ q = p) := fun h => (ne_of_lt hij) h.1
    simp [hadj, hij, h2]
  by_cases h2 : p = j ∧ q = i
  · obtain ⟨rfl, rfl⟩ := h2
    have hne : p ≠ q := ne_of_gt hij
    have hs : s(p, q) = s(q, p) := Sym2.eq_swap
    simp [hadj.symm, not_lt.2 hij.le, hne, hs]; ring
  simp only [h1, h2, if_false, add_zero, sub_zero]
  by_cases hpq : G.Adj p q
  · have hne : (⟨s(p, q), G.mem_edgeSet.2 hpq⟩ : G.edgeSet) ≠ ⟨s(i, j), G.mem_edgeSet.2 hadj⟩ := by
      intro h
      have := congrArg Subtype.val h
      simp only [Sym2.eq_iff] at this
      rcases this with h' | h'
      · exact h1 h'
      · exact h2 h'
    simp [hpq, Function.update_of_ne hne]
  · simp [hpq]

theorem sum_sel_left {u p : Fin n} (f : {v : Fin n // v ≠ u} → ℚ) :
    (∑ x : {v : Fin n // v ≠ u}, (if p = x.val then (1:ℚ) else 0) * f x) =
      if h : p = u then 0 else f ⟨p, h⟩ := by
  classical
  by_cases h : p = u
  · rw [dif_pos h]
    apply Finset.sum_eq_zero
    intro x _
    have : p ≠ x.val := fun e => x.2 (e ▸ h)
    simp [this]
  · rw [dif_neg h, Finset.sum_eq_single ⟨p, h⟩]
    · simp
    · intro b _ hb
      have : p ≠ b.val := fun e => hb (Subtype.ext e.symm)
      simp [this]
    · simp

theorem rank_del_eq (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) :
    (A.submatrix (fun v : {v : Fin n // v ≠ u} => v.val) (fun v : {v : Fin n // v ≠ u} => v.val)).rank =
      (zrc A u).rank := by
  classical
  apply le_antisymm
  · have : A.submatrix (fun v : {v : Fin n // v ≠ u} => v.val) (fun v : {v : Fin n // v ≠ u} => v.val) =
        (zrc A u).submatrix (fun v : {v : Fin n // v ≠ u} => v.val)
        (fun v : {v : Fin n // v ≠ u} => v.val) := by
      ext v w; simp [zrc, v.2, w.2]
    rw [this]; exact rank_submatrix_le _ _ _
  · let S : Matrix {v : Fin n // v ≠ u} {v : Fin n // v ≠ u} ℚ :=
      A.submatrix (fun v : {v : Fin n // v ≠ u} => v.val) (fun v : {v : Fin n // v ≠ u} => v.val)
    let P : Matrix (Fin n) {v : Fin n // v ≠ u} ℚ := fun p v => if p = v.val then 1 else 0
    have hPS : ∀ p y, (P * S) p y = if h : p = u then 0 else S ⟨p, h⟩ y := by
      intro p y
      rw [mul_apply]
      exact sum_sel_left (fun x => S x y)
    have hZ : zrc A u = (P * S) * P.transpose := by
      ext p q
      rw [mul_apply]
      have : ∀ x : {v : Fin n // v ≠ u}, (P * S) p x * P.transpose x q =
          (if q = x.val then (1:ℚ) else 0) * (P * S) p x := by
        intro x; rw [transpose_apply, mul_comm]
      simp only [this]
      rw [sum_sel_left (fun x => (P * S) p x)]
      by_cases hq : q = u
      · simp [zrc, hq]
      · rw [dif_neg hq, hPS]
        by_cases hp : p = u
        · simp [zrc, hp]
        · simp [zrc, hp, hq, S]
    have h1 : (zrc A u).rank ≤ (P * S).rank := by
      rw [hZ]; exact rank_mul_le_left _ _
    have h2 : (P * S).rank ≤ S.rank := rank_mul_le_right _ _
    exact h1.trans h2

theorem mem_deficiency_iff {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) (u : Fin n) :
    u ∈ deficiency A ↔ ∃ k, A *ᵥ k = 0 ∧ k u ≠ 0 := by
  classical
  rw [← mem_defi_iff hA]
  unfold deficiency defi
  simp [rank_del_eq]
theorem defi_core {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} (hne : i ≠ j)
    {d d' : ℚ} (hrank : (pertM A i j d).rank = A.rank) (hd'0 : d' ≠ 0) {u : Fin n} (hu' : ∃ g, pertM A i j d *ᵥ g = 0 ∧ g u ≠ 0)
    (hu : ∀ k, A *ᵥ k = 0 → k u = 0) : ∃ k, pertM A i j d' *ᵥ k = 0 ∧ k u ≠ 0 := by
  obtain ⟨g, hg, hgu⟩ := hu'
  have hd0 : d ≠ 0 := by
    intro h; rw [h, pertM_zero] at hg; exact hgu (hu g hg)
  by_cases hex : ∃ k0, A *ᵥ k0 = 0 ∧ (k0 i ≠ 0 ∨ k0 j ≠ 0)
  · obtain ⟨k0, hk0, hk0n⟩ := hex
    have hp := (mul_eq_zero.1 (pert_pair hA hk0 hg)).resolve_left hd0
    obtain ⟨k, hk, hki, hkj⟩ : ∃ k, A *ᵥ k = 0 ∧ k i = g i ∧ k j = g j := by
      rcases hk0n with h0 | h0
      · refine ⟨(g i / k0 i) • k0, by rw [Matrix.mulVec_smul, hk0, smul_zero], ?_, ?_⟩
        · simp [h0]
        · simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination -hp
      · refine ⟨(g j / k0 j) • k0, by rw [Matrix.mulVec_smul, hk0, smul_zero], ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination hp
        · simp [h0]
    by_cases hdd : d' = d
    · exact ⟨g, by rw [hdd]; exact hg, hgu⟩
    have hdd' : d - d' ≠ 0 := sub_ne_zero.2 (Ne.symm hdd)
    obtain ⟨t, htt⟩ : ∃ t, t * (d - d') = d' := ⟨d' / (d - d'), by field_simp⟩
    have ht0 : t ≠ 0 := by
      intro h; rw [h, zero_mul] at htt; exact hd'0 htt.symm
    have hAg : ∀ p, (A *ᵥ g) p = -(if p = i then d * g j else 0) + (if p = j then d * g i else 0) := by
      intro p; have := congrFun hg p; rw [pertM_mulVec] at this
      simp only [Pi.zero_apply] at this; linarith
    refine ⟨t • g + k, ?_, ?_⟩
    · ext p
      rw [pertM_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hk]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, hAg, hki, hkj]
      by_cases hpi : p = i
      · simp [hpi, hne]; linear_combination -(g j) * htt
      · by_cases hpj : p = j
        · simp [hpj, hne.symm]; linear_combination (g i) * htt
        · simp [hpi, hpj]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu k hk, add_zero]
      exact mul_ne_zero ht0 hgu
  · push Not at hex
    have hle : (LinearMap.ker (Matrix.mulVecLin A)) ≤ (LinearMap.ker (Matrix.mulVecLin (pertM A i j d))) := by
      intro v hv; rw [mem_ker] at hv ⊢
      exact pert_ker_of hv (hex v hv).1 (hex v hv).2
    have r1 := rank_add_ker A
    have r2 := rank_add_ker (pertM A i j d)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have : g ∈ (LinearMap.ker (Matrix.mulVecLin (pertM A i j d))) := mem_ker.2 hg
    rw [← heq, mem_ker] at this
    exact absurd (hu g this) hgu


end MSAux
open Matrix CatalyticMatching.General in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n))
    (a : G.edgeSet → ℚ) (e : G.edgeSet) (b : ℚ) (hb : TestValue n b)
    (k : ℕ) (hbase : (tutteEval G a).rank = k)
    (hequal : (tutteEval G (perturb a e b)).rank = k)
    (u : Fin n) (hu : u ∈ deficiency (tutteEval G (perturb a e b)) \ deficiency (tutteEval G a)) :
    ∀ c : ℚ, c ≠ a e → (tutteEval G (perturb a e c)).rank ≤ k := by
  intro c hc
  obtain ⟨i, j, hij, hadj, rfl⟩ := MSAux.exists_ij G e
  have hA := MSAux.tutte_skew G a
  rw [Set.mem_sdiff] at hu
  obtain ⟨hu', hu⟩ := hu
  simp only [perturb, MSAux.tutte_update G a hij hadj] at hu' hequal ⊢
  rw [MSAux.mem_deficiency_iff (MSAux.pertM_skew hA i j _)] at hu'
  rw [MSAux.mem_deficiency_iff hA] at hu
  push Not at hu
  subst hbase
  by_cases hex : ∃ k k' : Fin n → ℚ, (tutteEval G a) *ᵥ k = 0 ∧ (tutteEval G a) *ᵥ k' = 0 ∧
      k i * k' j ≠ k j * k' i
  · exfalso
    obtain ⟨k, k', hk, hk', hkk⟩ := hex
    obtain ⟨g, hg, hgu⟩ := hu'
    have hd0 : b - a ⟨s(i, j), G.mem_edgeSet.2 hadj⟩ ≠ 0 := by
      intro h; rw [h, MSAux.pertM_zero] at hg; exact hgu (hu g hg)
    have := MSAux.rank_pert_eq_add_two hA hd0 hk hk' hkk
    omega
  · push Not at hex
    exact MSAux.rank_pert_le hA _ hex
