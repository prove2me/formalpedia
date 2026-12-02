-- Prove2me | solution 1 for SetMultCost.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:00:33.472038+00:00
-- url     : https://prove2.me/submissions/7e770403-ad83-48f2-b424-5838d8a70f06

import Mathlib
import Definitions.hex_82.hex_29.Def_SetMultCost_IsSetMultilinearOn
import Definitions.hex_03.hex_67.Def_SetMultCost_relrk

section
namespace SetMultCost.Dev.L22
open scoped Kronecker TensorProduct


theorem finrank_range_map {K : Type*} [Field K] {V1 W1 V2 W2 : Type*}
    [AddCommGroup V1] [Module K V1] [AddCommGroup W1] [Module K W1]
    [AddCommGroup V2] [Module K V2] [AddCommGroup W2] [Module K W2]
    [FiniteDimensional K V1] [FiniteDimensional K V2]
    (f : V1 →ₗ[K] W1) (g : V2 →ₗ[K] W2) :
    Module.finrank K (LinearMap.range (TensorProduct.map f g)) =
      Module.finrank K (LinearMap.range f) * Module.finrank K (LinearMap.range g) := by
  have h1 : f = (LinearMap.range f).subtype ∘ₗ f.rangeRestrict := by ext; rfl
  have h2 : g = (LinearMap.range g).subtype ∘ₗ g.rangeRestrict := by ext; rfl
  have hmap : TensorProduct.map f g =
      TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype ∘ₗ
        TensorProduct.map f.rangeRestrict g.rangeRestrict := by
    rw [← TensorProduct.map_comp, ← h1, ← h2]
  have hsurj : Function.Surjective (TensorProduct.map f.rangeRestrict g.rangeRestrict) :=
    TensorProduct.map_surjective f.surjective_rangeRestrict g.surjective_rangeRestrict
  have hinj : Function.Injective
      (TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype) :=
    TensorProduct.map_injective_of_flat_flat _ _ (Submodule.subtype_injective _)
      (Submodule.subtype_injective _)
  have hr : LinearMap.range (TensorProduct.map f g) =
      LinearMap.range (TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype) := by
    rw [hmap, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]
  rw [hr, ← (LinearEquiv.ofInjective _ hinj).finrank_eq, Module.finrank_tensorProduct]

theorem rank_kronecker {K : Type*} [Field K] {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix l m K) (B : Matrix n p K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  rw [Matrix.rank_eq_finrank_range_toLin (A ⊗ₖ B) ((Pi.basisFun K l).tensorProduct (Pi.basisFun K n))
      ((Pi.basisFun K m).tensorProduct (Pi.basisFun K p)),
    Matrix.toLin_kronecker, finrank_range_map,
    ← Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun K l) (Pi.basisFun K m),
    ← Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun K n) (Pi.basisFun K p)]


variable {d : ℕ} {sz : Fin d → ℕ}

theorem pm_apply (U : Finset (Fin d)) (x : (i : U) → Fin (sz i)) (j : Fin d) (c : Fin (sz j)) :
    partialMonomial U x ⟨j, c⟩ = if h : j ∈ U then (if x ⟨j, h⟩ = c then 1 else 0) else 0 := by
  unfold partialMonomial
  rw [Finsupp.finsetSum_apply]
  by_cases h : j ∈ U
  · rw [dif_pos h, Finset.sum_eq_single ⟨j, h⟩]
    · rw [Finsupp.single_apply]
      simp
    · intro i _ hi
      rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hi
      have : i.1 = j := congrArg Sigma.fst heq
      exact Subtype.ext this
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finsupp.single_apply, if_neg]
    intro heq
    have : i.1 = j := congrArg Sigma.fst heq
    apply h
    rw [← this]
    exact i.2

theorem sum_part (m : Var d sz →₀ ℕ) (i : Fin d) :
    (m.sum fun x e => if x.1 = i then e else 0) = ∑ c : Fin (sz i), m ⟨i, c⟩ := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

def Shape (T : Finset (Fin d)) (m : Var d sz →₀ ℕ) : Prop :=
  ∀ i, ∑ c : Fin (sz i), m ⟨i, c⟩ = if i ∈ T then 1 else 0

theorem sm_iff (T : Finset (Fin d)) {F : Type*} [CommSemiring F] (Q : MvPolynomial (Var d sz) F) :
    IsSetMultilinearOn Sigma.fst T Q ↔ ∀ m ∈ Q.support, Shape T m := by
  unfold IsSetMultilinearOn Shape
  simp_rw [sum_part]

theorem shape_pm (U : Finset (Fin d)) (x : (i : U) → Fin (sz i)) :
    Shape U (partialMonomial U x) := by
  intro i
  simp_rw [pm_apply]
  by_cases h : i ∈ U
  · simp [h]
  · simp [h]

theorem shape_add {T1 T2 : Finset (Fin d)} (hT : Disjoint T1 T2) {a b : Var d sz →₀ ℕ}
    (ha : Shape T1 a) (hb : Shape T2 b) : Shape (T1 ∪ T2) (a + b) := by
  intro i
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, ha i, hb i, Finset.mem_union]
  by_cases h1 : i ∈ T1
  · have : i ∉ T2 := Finset.disjoint_left.1 hT h1
    simp [h1, this]
  · by_cases h2 : i ∈ T2 <;> simp [h1, h2]

theorem shape_zero_part {T : Finset (Fin d)} {m : Var d sz →₀ ℕ} (h : Shape T m) {i : Fin d}
    (hi : i ∉ T) (c : Fin (sz i)) : m ⟨i, c⟩ = 0 := by
  have := h i
  rw [if_neg hi, Finset.sum_eq_zero_iff] at this
  exact this c (Finset.mem_univ _)

/-- Key: coefficient of a product at `m1 + m2`. -/
theorem coeff_mul_shape {F : Type*} [CommRing F] {T1 T2 : Finset (Fin d)} (hT : Disjoint T1 T2)
    {Q1 Q2 : MvPolynomial (Var d sz) F} (h1 : IsSetMultilinearOn Sigma.fst T1 Q1)
    (h2 : IsSetMultilinearOn Sigma.fst T2 Q2) {m1 m2 : Var d sz →₀ ℕ}
    (hm1 : Shape T1 m1) (hm2 : Shape T2 m2) :
    MvPolynomial.coeff (m1 + m2) (Q1 * Q2) = MvPolynomial.coeff m1 Q1 * MvPolynomial.coeff m2 Q2 := by
  rw [sm_iff] at h1 h2
  rw [MvPolynomial.coeff_mul]
  have hmem : (m1, m2) ∈ Finset.HasAntidiagonal.antidiagonal (m1 + m2) := by simp
  rw [Finset.sum_eq_single_of_mem _ hmem]
  intro p hp hne
  obtain ⟨a, b⟩ := p
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_contra hz
  have ha0 : MvPolynomial.coeff a Q1 ≠ 0 := left_ne_zero_of_mul hz
  have hb0 : MvPolynomial.coeff b Q2 ≠ 0 := right_ne_zero_of_mul hz
  have ha := h1 a (MvPolynomial.mem_support_iff.2 ha0)
  have hb := h2 b (MvPolynomial.mem_support_iff.2 hb0)
  apply hne
  have hab : a = m1 := by
    ext ⟨j, c⟩
    have hp' : a ⟨j, c⟩ + b ⟨j, c⟩ = m1 ⟨j, c⟩ + m2 ⟨j, c⟩ := by
      have := congrArg (fun f : Var d sz →₀ ℕ => f ⟨j, c⟩) hp
      simpa using this
    by_cases hj1 : j ∈ T1
    · have hj2 : j ∉ T2 := Finset.disjoint_left.1 hT hj1
      have := shape_zero_part hb hj2 c
      have := shape_zero_part hm2 hj2 c
      omega
    · have := shape_zero_part ha hj1 c
      have := shape_zero_part hm1 hj1 c
      by_cases hj2 : j ∈ T2
      · omega
      · have := shape_zero_part hb hj2 c
        have := shape_zero_part hm2 hj2 c
        omega
  subst hab
  have : b = m2 := by
    have := hp
    exact add_left_cancel this
  rw [this]


theorem sm_mul {F : Type*} [CommRing F] {T1 T2 : Finset (Fin d)} (hT : Disjoint T1 T2)
    {Q1 Q2 : MvPolynomial (Var d sz) F} (h1 : IsSetMultilinearOn Sigma.fst T1 Q1)
    (h2 : IsSetMultilinearOn Sigma.fst T2 Q2) : IsSetMultilinearOn Sigma.fst (T1 ∪ T2) (Q1 * Q2) := by
  rw [sm_iff] at h1 h2 ⊢
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨a, b⟩ := p
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  exact shape_add hT (h1 a (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne)))
    (h2 b (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hne)))

theorem sm_one {F : Type*} [CommRing F] [Nontrivial F] :
    IsSetMultilinearOn Sigma.fst (∅ : Finset (Fin d)) (1 : MvPolynomial (Var d sz) F) := by
  rw [sm_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  have : (0 : Var d sz →₀ ℕ) = m := by
    by_contra h
    exact hm (if_neg h)
  subst this
  intro i
  simp

def res {U1 U : Finset (Fin d)} (h : U1 ⊆ U) (x : (i : U) → Fin (sz i)) : (i : U1) → Fin (sz i) :=
  fun i => x ⟨i.1, h i.2⟩

theorem pm_split {U U1 U2 : Finset (Fin d)} (hU : ∀ j, j ∈ U ↔ j ∈ U1 ∨ j ∈ U2)
    (hd : Disjoint U1 U2) (x : (i : U) → Fin (sz i)) :
    partialMonomial U x =
      partialMonomial U1 (res (fun j hj => (hU j).2 (Or.inl hj)) x) +
      partialMonomial U2 (res (fun j hj => (hU j).2 (Or.inr hj)) x) := by
  ext ⟨j, c⟩
  rw [Finsupp.add_apply, pm_apply, pm_apply, pm_apply]
  by_cases h1 : j ∈ U1
  · have h2 : j ∉ U2 := Finset.disjoint_left.1 hd h1
    simp [h1, h2, (hU j).2 (Or.inl h1), res]
    rfl
  · by_cases h2 : j ∈ U2
    · simp [h1, h2, (hU j).2 (Or.inr h2), res]
      rfl
    · have : j ∉ U := fun h => by rcases (hU j).1 h with h | h <;> contradiction
      simp [h1, h2, this]

theorem split_bij {U U1 U2 : Finset (Fin d)} (hU : ∀ j, j ∈ U ↔ j ∈ U1 ∨ j ∈ U2)
    (hd : Disjoint U1 U2) :
    Function.Bijective (fun x : (i : U) → Fin (sz i) =>
      ((res (fun j hj => (hU j).2 (Or.inl hj)) x, res (fun j hj => (hU j).2 (Or.inr hj)) x) :
        ((i : U1) → Fin (sz i)) × ((i : U2) → Fin (sz i)))) := by
  constructor
  · intro x x' h
    simp only [Prod.mk.injEq] at h
    funext i
    obtain ⟨hx1, hx2⟩ := h
    rcases (hU i.1).1 i.2 with h | h
    · exact congrFun hx1 ⟨i.1, h⟩
    · exact congrFun hx2 ⟨i.1, h⟩
  · rintro ⟨y1, y2⟩
    refine ⟨fun i => if h : i.1 ∈ U1 then y1 ⟨i.1, h⟩ else
      y2 ⟨i.1, ((hU i.1).1 i.2).resolve_left h⟩, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · funext i
      simp [res, i.2]
    · funext i
      have : i.1 ∉ U1 := Finset.disjoint_right.1 hd i.2
      simp [res, this]


theorem shape_entry (P T : Finset (Fin d)) (r : (i : ↥(T ∩ P)) → Fin (sz i))
    (c : (i : ↥(T \ P)) → Fin (sz i)) :
    Shape T (partialMonomial _ r + partialMonomial _ c) := by
  have hd : Disjoint (T ∩ P) (T \ P) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right Finset.disjoint_sdiff
  have := shape_add hd (shape_pm _ r) (shape_pm _ c)
  have e : (T ∩ P) ∪ (T \ P) = T := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rwa [e] at this

theorem rank_coeffMatrix_mul {F : Type*} [Field F] (P : Finset (Fin d)) {T1 T2 : Finset (Fin d)}
    (hT : Disjoint T1 T2) {Q1 Q2 : MvPolynomial (Var d sz) F}
    (h1 : IsSetMultilinearOn Sigma.fst T1 Q1) (h2 : IsSetMultilinearOn Sigma.fst T2 Q2) :
    (coeffMatrix P (T1 ∪ T2) (Q1 * Q2)).rank =
      (coeffMatrix P T1 Q1).rank * (coeffMatrix P T2 Q2).rank := by
  classical
  have hR : ∀ j, j ∈ (T1 ∪ T2) ∩ P ↔ j ∈ T1 ∩ P ∨ j ∈ T2 ∩ P := by
    intro j; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have hC : ∀ j, j ∈ (T1 ∪ T2) \ P ↔ j ∈ T1 \ P ∨ j ∈ T2 \ P := by
    intro j; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hRd : Disjoint (T1 ∩ P) (T2 ∩ P) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hT)
  have hCd : Disjoint (T1 \ P) (T2 \ P) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hT)
  let ρ := Equiv.ofBijective _ (split_bij (sz := sz) hR hRd)
  let γ := Equiv.ofBijective _ (split_bij (sz := sz) hC hCd)
  have key : coeffMatrix P (T1 ∪ T2) (Q1 * Q2) =
      (coeffMatrix P T1 Q1 ⊗ₖ coeffMatrix P T2 Q2).submatrix ρ γ := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, coeffMatrix, Matrix.of_apply]
    rw [← coeff_mul_shape hT h1 h2 (shape_entry P T1 _ _) (shape_entry P T2 _ _)]
    congr 1
    rw [pm_split hR hRd r, pm_split hC hCd c]
    simp only [ρ, γ, Equiv.ofBijective_apply]
    abel
  rw [key, Matrix.rank_submatrix, rank_kronecker]

theorem rank_add_le' {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have h : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_eq_one {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [Unique m] [Unique n]
    (A : Matrix m n K) (h : A default default = 1) : A.rank = 1 := by
  classical
  have : A = (1 : Matrix Unit Unit K).submatrix (Equiv.ofUnique m Unit) (Equiv.ofUnique n Unit) := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simp [h]
  rw [this, Matrix.rank_submatrix, Matrix.rank_one]
  simp

theorem rank_sum_le {F : Type*} [Field F] {m n ι : Type*} [Fintype m] [Fintype n] (S : Finset ι)
    (M : ι → Matrix m n F) : (∑ i ∈ S, M i).rank ≤ ∑ i ∈ S, (M i).rank := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

theorem coeffMatrix_sum {F : Type*} [CommRing F] {ι : Type*} (P T : Finset (Fin d)) (S : Finset ι)
    (Q : ι → MvPolynomial (Var d sz) F) :
    coeffMatrix P T (∑ i ∈ S, Q i) = ∑ i ∈ S, coeffMatrix P T (Q i) := by
  ext r c
  simp [coeffMatrix, MvPolynomial.coeff_sum, Matrix.sum_apply]

theorem coeffMatrix_one {F : Type*} [Field F] (P : Finset (Fin d)) :
    (coeffMatrix P ∅ (1 : MvPolynomial (Var d sz) F)).rank = 1 := by
  have e1 : IsEmpty ↥((∅ : Finset (Fin d)) ∩ P) := ⟨fun x => by simpa using x.2⟩
  have e2 : IsEmpty ↥((∅ : Finset (Fin d)) \ P) := ⟨fun x => by simpa using x.2⟩
  apply rank_eq_one
  simp [coeffMatrix, partialMonomial]

variable {A B : ℕ}

theorem relrkAB_mul {F : Type*} [Field F] (P : Finset (Fin d)) {T1 T2 : Finset (Fin d)}
    (hT : Disjoint T1 T2) {Q1 Q2 : MvPolynomial (Var d (sizeFn P A B)) F}
    (h1 : IsSetMultilinearOn Sigma.fst T1 Q1) (h2 : IsSetMultilinearOn Sigma.fst T2 Q2) :
    relrkAB A B P (T1 ∪ T2) (Q1 * Q2) = relrkAB A B P T1 Q1 * relrkAB A B P T2 Q2 := by
  unfold relrkAB
  rw [rank_coeffMatrix_mul P hT h1 h2, Nat.cast_mul, div_mul_div_comm]
  congr 1
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have e1 : ((T1 ∪ T2) ∩ P).card = (T1 ∩ P).card + (T2 ∩ P).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hT))
  have e2 : ((T1 ∪ T2) \ P).card = (T1 \ P).card + (T2 \ P).card := by
    rw [Finset.union_sdiff_distrib]
    exact Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hT))
  rw [e1, e2, pow_add, pow_add]
  ring

theorem relrkAB_prod {F : Type*} [Field F] (P : Finset (Fin d)) {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (Ts : ι → Finset (Fin d)) (Q : ι → MvPolynomial (Var d (sizeFn P A B)) F)
    (hQ : ∀ i ∈ S, IsSetMultilinearOn Sigma.fst (Ts i) (Q i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ts i) (Ts j)) :
    IsSetMultilinearOn Sigma.fst (S.biUnion Ts) (∏ i ∈ S, Q i) ∧
      relrkAB A B P (S.biUnion Ts) (∏ i ∈ S, Q i) = ∏ i ∈ S, relrkAB A B P (Ts i) (Q i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using sm_one, ?_⟩
    simp only [Finset.biUnion_empty, Finset.prod_empty]
    unfold relrkAB
    rw [coeffMatrix_one]
    simp
  | insert a S ha ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hQ i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have hdis : Disjoint (Ts a) (S.biUnion Ts) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj))
    have hQa := hQ a (Finset.mem_insert_self _ _)
    rw [Finset.biUnion_insert, Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨sm_mul hdis hQa ih1, by rw [relrkAB_mul P hdis hQa ih1, ih2]⟩


theorem card_rows (P T : Finset (Fin d)) (A B : ℕ) :
    Fintype.card ((i : ↥(T ∩ P)) → Fin (sizeFn P A B i.1)) = A ^ (T ∩ P).card := by
  rw [Fintype.card_pi]
  have : ∀ i : ↥(T ∩ P), Fintype.card (Fin (sizeFn P A B i.1)) = A := fun i => by
    simp [sizeFn, (Finset.mem_inter.1 i.2).2]
  simp [this]

theorem card_cols (P T : Finset (Fin d)) (A B : ℕ) :
    Fintype.card ((i : ↥(T \ P)) → Fin (sizeFn P A B i.1)) = B ^ (T \ P).card := by
  rw [Fintype.card_pi]
  have : ∀ i : ↥(T \ P), Fintype.card (Fin (sizeFn P A B i.1)) = B := fun i => by
    simp [sizeFn, (Finset.mem_sdiff.1 i.2).2]
  simp [this]

theorem rank_le_rows {F : Type*} [Field F] (P T : Finset (Fin d)) (A B : ℕ)
    (Q : MvPolynomial (Var d (sizeFn P A B)) F) :
    (coeffMatrix P T Q).rank ≤ A ^ (T ∩ P).card := by
  have := Matrix.rank_le_card_height (coeffMatrix P T Q)
  rwa [card_rows] at this

theorem rank_le_cols {F : Type*} [Field F] (P T : Finset (Fin d)) (A B : ℕ)
    (Q : MvPolynomial (Var d (sizeFn P A B)) F) :
    (coeffMatrix P T Q).rank ≤ B ^ (T \ P).card := by
  have := Matrix.rank_le_card_width (coeffMatrix P T Q)
  rwa [card_cols] at this

/-- `x^k ≤ 4 A^k`. -/
theorem pow_floor_le (x : ℝ) (A k : ℕ) (hk : (k : ℝ) ≤ x) (hxA : x < A + 1) (hA : 1 ≤ A) :
    x ^ k ≤ 4 * (A : ℝ) ^ k := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hk
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hkA : k ≤ A := by
    have : (k : ℝ) < A + 1 := lt_of_le_of_lt hk hxA
    have : k < A + 1 := by exact_mod_cast this
    omega
  have h1 : x ≤ A * (1 + 1 / A) := by
    have : (A : ℝ) * (1 + 1 / A) = A + 1 := by field_simp
    linarith
  have h2 : x ^ k ≤ ((A : ℝ) * (1 + 1 / A)) ^ k := pow_le_pow_left₀ hx0 h1 k
  have h3 : (1 + 1 / (A : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (A : ℝ)) ^ k ≤ (Real.exp (1 / A)) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (A : ℝ))]
      _ = Real.exp (k * (1 / A)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.2
          rw [mul_one_div, div_le_one hApos]
          exact_mod_cast hkA
  have h4 := Real.exp_one_lt_d9
  rw [mul_pow] at h2
  have h5 : (0 : ℝ) ≤ (A : ℝ) ^ k := by positivity
  nlinarith


theorem rpow_alpha_k (n : ℝ) (hn : 0 < n) (α : ℝ) (k : ℕ) : n ^ (α * k) = (n ^ α) ^ k := by
  rw [Real.rpow_mul hn.le, Real.rpow_natCast]

theorem facts {d n : ℕ} (α : ℝ) (hα : 0 < α) (hd : 1 ≤ d) (hn : (d : ℝ) ≤ (n : ℝ) ^ α) :
    0 < (n : ℝ) ∧ 1 ≤ ⌊(n : ℝ) ^ α⌋₊ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [Real.zero_rpow hα.ne'] at hn
      linarith
    · exact_mod_cast h
  · exact (Nat.one_le_floor_iff _).2 (le_trans hd1 hn)


theorem clause3_core {F : Type*} [Field F] {d : ℕ} (A n : ℕ) (α : ℝ) (hn0 : 0 < (n : ℝ))
    (hA : 1 ≤ A) (hAx : (A : ℝ) ≤ (n : ℝ) ^ α) (hxA : (n : ℝ) ^ α < A + 1)
    (hn : (d : ℝ) ≤ (n : ℝ) ^ α) (P T : Finset (Fin d))
    (Q : MvPolynomial (Var d (sizeFn P A n)) F) :
    ((coeffMatrix P T Q).rank : ℝ) /
          (n : ℝ) ^ (((T \ P).card + α * (T ∩ P).card) / 2) ≤ relrkAB A n P T Q ∧
      relrkAB A n P T Q ≤ 2 * ((coeffMatrix P T Q).rank : ℝ) /
          (n : ℝ) ^ (((T \ P).card + α * (T ∩ P).card) / 2) := by
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set x := (n : ℝ) ^ α with hx
  set k := (T ∩ P).card with hk
  set l := (T \ P).card with hl
  set r : ℝ := ((coeffMatrix P T Q).rank : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hkd : k ≤ d := by
    calc k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast hkd) hn
  have hR : (A : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ (by positivity) hAx k
  have hy : x ^ k ≤ 4 * (A : ℝ) ^ k := pow_floor_le x A k hkx hxA hA
  have hRpos : 0 < (A : ℝ) ^ k := by positivity
  have hCpos : 0 < (n : ℝ) ^ l := by positivity
  have hrel : relrkAB A n P T Q = r / √(((A : ℝ) ^ k) * (n : ℝ) ^ l) := rfl
  have hDpos : 0 < (n : ℝ) ^ (((l : ℝ) + α * k) / 2) := Real.rpow_pos_of_pos hn0 _
  have hD2 : ((n : ℝ) ^ (((l : ℝ) + α * k) / 2)) ^ 2 = (n : ℝ) ^ l * x ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have : ((l : ℝ) + α * k) / 2 * ((2 : ℕ) : ℝ) = (l : ℝ) + α * k := by push_cast; ring
    rw [this, Real.rpow_add hn0, Real.rpow_natCast, rpow_alpha_k _ hn0]
  have hsq : 0 < √(((A : ℝ) ^ k) * (n : ℝ) ^ l) := Real.sqrt_pos.2 (by positivity)
  have hsq2 : (√(((A : ℝ) ^ k) * (n : ℝ) ^ l)) ^ 2 = ((A : ℝ) ^ k) * (n : ℝ) ^ l :=
    Real.sq_sqrt (by positivity)
  rw [hrel]
  set D := (n : ℝ) ^ (((l : ℝ) + α * k) / 2) with hDdef
  set s := √(((A : ℝ) ^ k) * (n : ℝ) ^ l) with hsdef
  constructor
  · apply div_le_div_of_nonneg_left hr0 hsq
    by_contra hcon
    push Not at hcon
    nlinarith
  · rw [div_le_div_iff₀ hsq hDpos]
    have : D ≤ 2 * s := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith


theorem clause4_core {F : Type*} [Field F] {d : ℕ} (A n : ℕ) (α : ℝ) (hn0 : 0 < (n : ℝ))
    (hA : 1 ≤ A) (hAx : (A : ℝ) ≤ (n : ℝ) ^ α) (hxA : (n : ℝ) ^ α < A + 1)
    (h1 : 1 < (n : ℝ) ^ α) (P T : Finset (Fin d))
    (Q : MvPolynomial (Var d (sizeFn P A n)) F) :
    relrkAB A n P T Q ≤ 1 / (n : ℝ) ^ (|α * ((T ∩ P).card : ℝ) - ((T \ P).card : ℝ)| / 2) *
        (1 / (1 - 1 / (n : ℝ) ^ α) ^ (((T ∩ P).card : ℝ) / 2)) := by
  set x := (n : ℝ) ^ α with hx
  set k := (T ∩ P).card with hk
  set l := (T \ P).card with hl
  set r : ℝ := ((coeffMatrix P T Q).rank : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hrR : r ≤ (A : ℝ) ^ k := by
    have := (Nat.cast_le (α := ℝ)).2 (rank_le_rows P T A n Q)
    push_cast at this
    exact this
  have hrC : r ≤ (n : ℝ) ^ l := by
    have := (Nat.cast_le (α := ℝ)).2 (rank_le_cols P T A n Q)
    push_cast at this
    exact this
  set R := (A : ℝ) ^ k with hRdef
  set C := (n : ℝ) ^ l with hCdef
  set y := x ^ k with hydef
  set W := (1 - 1 / x) ^ k with hWdef
  have hRpos : 0 < R := by positivity
  have hCpos : 0 < C := by positivity
  have hw0 : 0 < 1 - 1 / x := by
    have : 1 / x < 1 := by rw [div_lt_one hx0]; exact h1
    linarith
  have hinv : 0 < 1 / x := by positivity
  have hW1 : W ≤ 1 := pow_le_one₀ hw0.le (by linarith)
  have hWpos : 0 < W := by positivity
  have hyW : y * W ≤ R := by
    have e : y * W = (x - 1) ^ k := by
      rw [hydef, hWdef, ← mul_pow]
      congr 1
      field_simp
    rw [e]
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  have hyR : R ≤ y := pow_le_pow_left₀ (by positivity) (by linarith) k
  have hrel : relrkAB A n P T Q = r / √(R * C) := rfl
  set s1 := (n : ℝ) ^ (|α * (k : ℝ) - (l : ℝ)| / 2) with hs1
  set s2 := (1 - 1 / x) ^ ((k : ℝ) / 2) with hs2
  have hs1pos : 0 < s1 := Real.rpow_pos_of_pos hn0 _
  have hs2pos : 0 < s2 := Real.rpow_pos_of_pos hw0 _
  set E := (n : ℝ) ^ |α * (k : ℝ) - (l : ℝ)| with hE
  have hs1sq : s1 ^ 2 = E := by
    rw [hs1, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast; ring
  have hs2sq : s2 ^ 2 = W := by
    rw [hs2, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le, hWdef, ← Real.rpow_natCast]
    congr 1
    push_cast; ring
  have hy' : (n : ℝ) ^ (α * (k : ℝ)) = y := rpow_alpha_k _ hn0 α k
  have hC' : (n : ℝ) ^ ((l : ℝ)) = C := Real.rpow_natCast _ _
  have hkey : r ^ 2 * E * W ≤ R * C := by
    rcases le_total (l : ℝ) (α * k) with hle | hle
    · -- E = y / C
      have hEC : E * C = y := by
        rw [hE, abs_of_nonneg (by linarith), ← hC', ← Real.rpow_add hn0, ← hy']
        congr 1; ring
      have hr2 : r ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hr0 hrC 2
      have : (r ^ 2 * E * W) * C ≤ (R * C) * C := by
        calc (r ^ 2 * E * W) * C = r ^ 2 * W * (E * C) := by ring
          _ = r ^ 2 * W * y := by rw [hEC]
          _ ≤ C ^ 2 * W * y := by gcongr
          _ = C ^ 2 * (y * W) := by ring
          _ ≤ C ^ 2 * R := by gcongr
          _ = (R * C) * C := by ring
      exact le_of_mul_le_mul_right this hCpos
    · -- E = C / y
      have hEy : E * y = C := by
        rw [hE, abs_of_nonpos (by linarith), ← hy', ← Real.rpow_add hn0, ← hC']
        congr 1; ring
      have hypos : 0 < y := by positivity
      have hr2 : r ^ 2 ≤ R * y := by
        have : r ≤ y := le_trans hrR hyR
        nlinarith
      have : (r ^ 2 * E * W) * y ≤ (R * C) * y := by
        calc (r ^ 2 * E * W) * y = r ^ 2 * W * (E * y) := by ring
          _ = r ^ 2 * W * C := by rw [hEy]
          _ ≤ r ^ 2 * 1 * C := by gcongr
          _ ≤ R * y * C := mul_le_mul_of_nonneg_right (by linarith) hCpos.le
          _ = (R * C) * y := by ring
      exact le_of_mul_le_mul_right this hypos
  have hsq : 0 < √(R * C) := Real.sqrt_pos.2 (by positivity)
  rw [hrel, one_div_mul_one_div, div_le_div_iff₀ hsq (by positivity)]
  rw [one_mul]
  have : (r * (s1 * s2)) ^ 2 ≤ R * C := by
    calc (r * (s1 * s2)) ^ 2 = r ^ 2 * s1 ^ 2 * s2 ^ 2 := by ring
      _ = r ^ 2 * E * W := by rw [hs1sq, hs2sq]
      _ ≤ R * C := hkey
  have h := Real.abs_le_sqrt this
  rw [abs_of_nonneg (by positivity)] at h
  exact h

end SetMultCost.Dev.L22

namespace SetMultCost

/-- **Lemma 2.2 (Properties of the complexity measure).** -/
theorem chk_lemma_2_2 (F : Type*) [Field F] {d n : ℕ} (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hd : 1 ≤ d)
    (hn : (d : ℝ) ≤ (n : ℝ) ^ α) (P : Finset (Fin d)) :
    (∀ (T : Finset (Fin d)) (s : ℕ) (Q : Fin s → MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F),
      (∀ i, IsSetMultilinearOn Sigma.fst T (Q i)) →
      relrk n α P T (∑ i, Q i) ≤ ∑ i, relrk n α P T (Q i)) ∧
    (∀ (s : ℕ) (Q : Fin s → MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F)
      (Ts : Fin s → Finset (Fin d)),
      (∀ i, IsSetMultilinearOn Sigma.fst (Ts i) (Q i)) →
      (∀ i j, i ≠ j → Disjoint (Ts i) (Ts j)) →
      relrk n α P (Finset.univ.biUnion Ts) (∏ i, Q i) = ∏ i, relrk n α P (Ts i) (Q i)) ∧
    (∀ (T : Finset (Fin d)) (Q : MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F),
      IsSetMultilinearOn Sigma.fst T Q →
      ((coeffMatrix P T Q).rank : ℝ) /
          (n : ℝ) ^ (((T \ P).card + α * (T ∩ P).card) / 2) ≤ relrk n α P T Q ∧
      relrk n α P T Q ≤ 2 * ((coeffMatrix P T Q).rank : ℝ) /
          (n : ℝ) ^ (((T \ P).card + α * (T ∩ P).card) / 2)) ∧
    (1 < (n : ℝ) ^ α →
      ∀ (T : Finset (Fin d)) (Q : MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F),
      IsSetMultilinearOn Sigma.fst T Q →
      relrk n α P T Q ≤ 1 / (n : ℝ) ^ (|α * ((T ∩ P).card : ℝ) - ((T \ P).card : ℝ)| / 2) *
        (1 / (1 - 1 / (n : ℝ) ^ α) ^ (((T ∩ P).card : ℝ) / 2))) := by
  obtain ⟨hn0, hA⟩ := Dev.L22.facts α hα hd hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : (1 : ℝ) ≤ (n : ℝ) ^ α := le_trans hd1 hn
  have hAx : ((⌊(n : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by linarith)
  have hxA : (n : ℝ) ^ α < (⌊(n : ℝ) ^ α⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T s Q _
    have h := Dev.L22.rank_sum_le (Finset.univ : Finset (Fin s)) (fun i => coeffMatrix P T (Q i))
    rw [← Dev.L22.coeffMatrix_sum] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show relrkAB ⌊(n : ℝ) ^ α⌋₊ n P T (∑ i, Q i) ≤ ∑ i, relrkAB ⌊(n : ℝ) ^ α⌋₊ n P T (Q i)
    unfold relrkAB
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right h' (Real.sqrt_nonneg _)
  · intro s Q Ts hQ hdis
    exact (Dev.L22.relrkAB_prod (A := ⌊(n : ℝ) ^ α⌋₊) (B := n) P Finset.univ Ts Q
      (fun i _ => hQ i) (fun i _ j _ hij => hdis i j hij)).2
  · intro T Q _
    exact Dev.L22.clause3_core ⌊(n : ℝ) ^ α⌋₊ n α hn0 hA hAx hxA hn P T Q
  · intro h1 T Q _
    exact Dev.L22.clause4_core ⌊(n : ℝ) ^ α⌋₊ n α hn0 hA hAx hxA h1 P T Q

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_2_2 := @SetMultCost.chk_lemma_2_2
