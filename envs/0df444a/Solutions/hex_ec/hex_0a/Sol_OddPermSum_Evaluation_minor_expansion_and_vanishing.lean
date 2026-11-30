-- Prove2me | solution 1 for OddPermSum.Evaluation.minor_expansion_and_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:12.802515+00:00
-- url     : https://prove2.me/submissions/e842d4fd-04e1-422c-847a-c74578a3b9c4

import Definitions.hex_a7.hex_c4.Def_OddPermSum_Evaluation_gradient
import Definitions.hex_60.hex_5b.Def_OddPermSum_Evaluation_orderedMinor

set_option autoImplicit false
open Finset
namespace OPS.MA
open OddPermSum.Evaluation

theorem pderiv_prod {σ R ι : Type*} [CommRing R] [DecidableEq ι] (v : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv v (∏ h ∈ s, f h) =
      ∑ h ∈ s, (∏ h' ∈ s.erase h, f h') * MvPolynomial.pderiv v (f h) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, MvPolynomial.pderiv_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    · ring
    · apply sum_congr rfl; intro h hh
      have : a ≠ h := fun e => ha (e ▸ hh)
      rw [erase_insert_of_ne this, prod_insert (fun e => ha (mem_of_mem_erase e))]; ring

theorem gradient_eq_sum {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    gradient A j i = ∑ π : Equiv.Perm (Fin n),
      if Equiv.Perm.sign π = -1 ∧ π i = j then ∏ h ∈ univ.erase i, A h (π h) else 0 := by
  classical
  unfold OddPermSum.Evaluation.gradient oddPolynomial
  rw [map_sum, map_sum]; apply sum_congr rfl; intro π _
  by_cases hs : Equiv.Perm.sign π = -1
  · simp only [hs, if_true, true_and]
    rw [pderiv_prod, sum_eq_single i]
    · rw [MvPolynomial.pderiv_X]
      by_cases hij : π i = j
      · simp [hij, Pi.single_apply]
      · have : (i, π i) ≠ (i, j) := by simp [hij]
        simp [hij, Pi.single_apply, this]
    · intro h _ hne
      rw [MvPolynomial.pderiv_X]
      have : (h, π h) ≠ (i, j) := by simp [hne]
      simp [Pi.single_apply, this]
    · simp
  · simp [hs]


theorem oddPolynomial_le_one {R : Type*} [CommRing R] {n : ℕ} (hn : n ≤ 1) :
    oddPolynomial R n = 0 := by
  unfold oddPolynomial
  apply sum_eq_zero; intro π _
  have : π = 1 := by
    ext x; have : Subsingleton (Fin n) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h | h <;> subst h <;> infer_instance
    exact congrArg Fin.val (Subsingleton.elim _ _)
  subst this; simp

theorem rank_updateRow_le {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (i : Fin n) (v : Fin n → F) : (A.updateRow i v).rank ≤ A.rank + 1 := by
  have hdecomp : A.updateRow i v = A + Matrix.vecMulVec (Pi.single i 1) (v - A i) := by
    ext a b
    by_cases h : a = i
    · subst h; simp [Matrix.vecMulVec_apply]
    · simp [Matrix.updateRow_ne h, Matrix.vecMulVec_apply, Pi.single_apply, h]
  rw [hdecomp]
  have h1 := Matrix.rank_vecMulVec_le (Pi.single i (1:F)) (v - A i)
  unfold Matrix.rank at *
  rw [Matrix.mulVecLin_add]
  set f := A.mulVecLin
  set g := (Matrix.vecMulVec (Pi.single i (1:F)) (v - A i)).mulVecLin
  have e1 : Module.finrank F (LinearMap.range (f + g)) ≤ Module.finrank F (LinearMap.range f ⊔ LinearMap.range g : Submodule F (Fin n → F)) :=
    Submodule.finrank_mono (LinearMap.range_add_le _ _)
  have e2 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range f) (LinearMap.range g)
  omega


theorem perm_sum_bij {R : Type*} [CommRing R] {n m : ℕ} (I J : Finset (Fin n)) (hI : I.card = m)
    (hJ : J.card = m) (i j k l : Fin n) (hIc : ∀ h, h ∉ I ↔ (h = i ∨ h = j))
    (hJc : ∀ y, y ∉ J ↔ (y = k ∨ y = l)) (hij : i ≠ j) (hkl : k ≠ l)
    (A : Matrix (Fin n) (Fin n) R) :
    ∑ σ : Equiv.Perm (Fin m), ∏ a, A (I.orderEmbOfFin hI (σ a)) (J.orderEmbOfFin hJ a) =
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => π i = k ∧ π j = l),
        ∏ h ∈ I, A h (π h) := by
  classical
  set isoI := I.orderIsoOfFin hI with hisoI
  set isoJ := J.orderIsoOfFin hJ with hisoJ
  have hiI : i ∉ I := (hIc i).2 (Or.inl rfl)
  have hjI : j ∉ I := (hIc j).2 (Or.inr rfl)
  have hkJ : k ∉ J := (hJc k).2 (Or.inl rfl)
  have hlJ : l ∉ J := (hJc l).2 (Or.inr rfl)
  let g : Equiv.Perm (Fin m) → Fin n → Fin n := fun σ h =>
    if hh : h ∈ I then (isoJ (σ.symm (isoI.symm ⟨h, hh⟩)) : Fin n) else if h = i then k else l
  have gI : ∀ σ h (hh : h ∈ I), g σ h = (isoJ (σ.symm (isoI.symm ⟨h, hh⟩)) : Fin n) := by
    intro σ h hh; simp only [g, dif_pos hh]
  have gJ : ∀ σ h (hh : h ∈ I), g σ h ∈ J := by
    intro σ h hh; rw [gI σ h hh]; exact (isoJ _).2
  have gi : ∀ σ, g σ i = k := by intro σ; simp [g, hiI]
  have gj : ∀ σ, g σ j = l := by intro σ; simp [g, hjI, Ne.symm hij]
  have gnot : ∀ σ h, h ∉ I → g σ h ∉ J := by
    intro σ h hh
    rcases (hIc h).1 hh with rfl | rfl
    · rw [gi]; exact hkJ
    · rw [gj]; exact hlJ
  have ginj : ∀ σ, Function.Injective (g σ) := by
    intro σ h1 h2 he
    by_cases h1I : h1 ∈ I <;> by_cases h2I : h2 ∈ I
    · rw [gI σ h1 h1I, gI σ h2 h2I] at he
      have e1 := isoJ.injective (Subtype.ext he)
      have e2 := isoI.symm.injective (σ.symm.injective e1)
      exact congrArg Subtype.val e2
    · exact absurd (he ▸ gJ σ h1 h1I) (gnot σ h2 h2I)
    · exact absurd (he.symm ▸ gJ σ h2 h2I) (gnot σ h1 h1I)
    · rcases (hIc h1).1 h1I with rfl | rfl <;> rcases (hIc h2).1 h2I with rfl | rfl
      · rfl
      · rw [gi, gj] at he; exact absurd he hkl
      · rw [gi, gj] at he; exact absurd he.symm hkl
      · rfl
  have hiso : ∀ (b : Fin m) (hb : I.orderEmbOfFin hI b ∈ I),
      isoI.symm ⟨I.orderEmbOfFin hI b, hb⟩ = b := by
    intro b hb
    have : (⟨I.orderEmbOfFin hI b, hb⟩ : {x // x ∈ I}) = isoI b := Subtype.ext rfl
    rw [this, OrderIso.symm_apply_apply]
  have gE : ∀ σ (b : Fin m), g σ (I.orderEmbOfFin hI b) = J.orderEmbOfFin hJ (σ.symm b) := by
    intro σ b
    rw [gI σ _ (I.orderEmbOfFin_mem hI b), hiso]; rfl
  have hisoJ' : ∀ (b : Fin m) (hb : J.orderEmbOfFin hJ b ∈ J),
      isoJ.symm ⟨J.orderEmbOfFin hJ b, hb⟩ = b := by
    intro b hb
    have : (⟨J.orderEmbOfFin hJ b, hb⟩ : {x // x ∈ J}) = isoJ b := Subtype.ext rfl
    rw [this, OrderIso.symm_apply_apply]
  have memJ : ∀ π : Equiv.Perm (Fin n), (π i = k ∧ π j = l) →
      ∀ b : Fin m, π (I.orderEmbOfFin hI b) ∈ J := by
    intro π hπ' b
    by_contra hb
    have hnI := I.orderEmbOfFin_mem hI b
    rcases (hJc _).1 hb with e | e
    · rw [← hπ'.1] at e; exact hiI (π.injective e ▸ hnI)
    · rw [← hπ'.2] at e; exact hjI (π.injective e ▸ hnI)
  let τ : (π : Equiv.Perm (Fin n)) → (π i = k ∧ π j = l) → Fin m → Fin m :=
    fun π hπ b => isoJ.symm ⟨π (I.orderEmbOfFin hI b), memJ π hπ b⟩
  have τinj : ∀ π hπ, Function.Injective (τ π hπ) := by
    intro π hπ b1 b2 he
    have := congrArg Subtype.val (isoJ.symm.injective he)
    exact (I.orderEmbOfFin hI).injective (π.injective this)
  have τspec : ∀ π hπ b, J.orderEmbOfFin hJ (τ π hπ b) = π (I.orderEmbOfFin hI b) := by
    intro π hπ b
    show ((isoJ (isoJ.symm ⟨π (I.orderEmbOfFin hI b), memJ π hπ b⟩) : {x // x ∈ J}) : Fin n) = _
    rw [OrderIso.apply_symm_apply]
  have prodI : ∀ f : Fin n → R, ∏ h ∈ I, f h = ∏ b : Fin m, f (I.orderEmbOfFin hI b) := by
    intro f
    rw [← Finset.prod_coe_sort, ← Equiv.prod_comp isoI.toEquiv]; rfl
  symm
  refine Finset.sum_bij' (fun π hπ => (Equiv.ofBijective (τ π (mem_filter.1 hπ).2)
      (Finite.injective_iff_bijective.1 (τinj π (mem_filter.1 hπ).2))).symm)
    (fun σ _ => Equiv.ofBijective (g σ) (Finite.injective_iff_bijective.1 (ginj σ))) ?_ ?_ ?_ ?_ ?_
  · intro π hπ; exact mem_univ _
  · intro σ _
    simp only [mem_filter, mem_univ, true_and, Equiv.ofBijective_apply]
    exact ⟨gi σ, gj σ⟩
  · intro π hπ
    have hπ' : π i = k ∧ π j = l := (mem_filter.1 hπ).2
    ext h
    simp only [Equiv.ofBijective_apply]
    by_cases hh : h ∈ I
    · obtain ⟨b, hb⟩ : ∃ b, isoI b = ⟨h, hh⟩ := isoI.surjective _
      have hbe : I.orderEmbOfFin hI b = h := congrArg Subtype.val hb
      rw [← hbe, gE, Equiv.symm_symm, Equiv.ofBijective_apply, τspec π hπ']
    · rcases (hIc h).1 hh with rfl | rfl
      · rw [gi, hπ'.1]
      · rw [gj, hπ'.2]
  · intro σ _
    apply Equiv.ext; intro b
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    apply (J.orderEmbOfFin hJ).injective
    rw [τspec _ ⟨gi σ, gj σ⟩, Equiv.ofBijective_apply, gE, Equiv.symm_apply_apply]
  · intro π hπ
    have hπ' : π i = k ∧ π j = l := (mem_filter.1 hπ).2
    set σ := (Equiv.ofBijective (τ π hπ') (Finite.injective_iff_bijective.1 (τinj π hπ'))).symm
    rw [prodI, ← Equiv.prod_comp σ (fun b => A (I.orderEmbOfFin hI b) (π (I.orderEmbOfFin hI b)))]
    apply prod_congr rfl; intro a _
    congr 1
    rw [← τspec π hπ']
    congr 1
    show τ π hπ' (σ a) = a
    have : τ π hπ' (σ a) = (Equiv.ofBijective (τ π hπ') (Finite.injective_iff_bijective.1 (τinj π hπ'))) (σ a) := rfl
    rw [this, Equiv.apply_symm_apply]

theorem odd_indicator {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (if Equiv.Perm.sign π = -1 then (1 : R) else 0) =
      ∑ i, ∑ j, if i < j ∧ π j < π i then (1 : R) else 0 := by
  set N : ℕ := ∑ i, ∑ j, if i < j ∧ π j < π i then 1 else 0 with hN
  have hsign : Equiv.Perm.sign π = (-1) ^ N := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, hN, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl; intro i _
    rw [← prod_pow_eq_pow_sum]
    rw [← prod_filter_mul_prod_filter_not univ (fun j => i < j)]
    have h2 : ∏ j ∈ univ.filter (fun j => ¬ i < j),
        ((-1 : ℤˣ) ^ (if i < j ∧ π j < π i then 1 else 0)) = 1 := by
      apply prod_eq_one; intro j hj; simp at hj; simp [not_lt.2 hj]
    rw [h2, mul_one]
    have : univ.filter (fun j => i < j) = Ioi i := by ext; simp
    rw [this]; apply prod_congr rfl; intro j hj
    have hij : i < j := by simpa using hj
    have hne : π i ≠ π j := fun e => (ne_of_lt hij) (π.injective e)
    by_cases h : π i < π j
    · simp [h, hij, not_lt.2 h.le]
    · have : π j < π i := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
      simp [h, hij, this]
  have hR : ((N : ℕ) : R) = ∑ i, ∑ j, if i < j ∧ π j < π i then (1 : R) else 0 := by
    rw [hN]; push_cast; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [← hR, hsign]
  have hiff := neg_one_pow_eq_neg_one_iff_odd (R := ℤˣ) (n := N) (by decide)
  rcases Nat.even_or_odd N with h | h
  · rw [if_neg (fun e => Nat.not_odd_iff_even.2 h (hiff.1 e)),
      natCast_eq_zero_of_even_of_two_eq_zero h (CharTwo.two_eq_zero)]
  · rw [if_pos (hiff.2 h), natCast_eq_one_of_odd_of_two_eq_zero h (CharTwo.two_eq_zero)]
theorem phi_eq_sum {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  unfold phi oddPolynomial
  rw [map_sum]; apply sum_congr rfl; intro π _
  split_ifs <;> simp

theorem card_compl_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (univ \ ({i, j} : Finset (Fin n))).card = n - 2 := by
  rw [Finset.card_univ_sdiff, Finset.card_pair hij, Fintype.card_fin]

theorem complementaryMinor_eq {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    complementaryMinor A i j k l = ∑ π : Equiv.Perm (Fin n),
      if π i = k ∧ π j = l then ∏ h ∈ univ \ ({i, j} : Finset (Fin n)), A h (π h) else 0 := by
  classical
  unfold complementaryMinor
  have hc : (univ \ ({k, l} : Finset (Fin n))).card = (univ \ ({i, j} : Finset (Fin n))).card := by
    rw [card_compl_pair _ _ hij, card_compl_pair _ _ hkl]
  simp only
  rw [dif_pos hc]
  unfold orderedMinor
  rw [Matrix.det_apply]
  have hs : ∀ σ : Equiv.Perm (Fin (univ \ ({i, j} : Finset (Fin n))).card),
      Equiv.Perm.sign σ • ∏ a, (A.submatrix ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl)
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc)) (σ a) a =
      ∏ a, A ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl (σ a))
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc a) := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Units.smul_def, CharTwo.neg_eq]
  rw [sum_congr rfl (fun σ _ => hs σ)]
  rw [perm_sum_bij _ _ rfl hc i j k l (by intro h; simp; tauto) (by intro h; simp; tauto) hij hkl A]
  rw [sum_filter]

theorem phi_expand {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ i, ∑ j, ∑ k, ∑ l,
      if i < j ∧ l < k then A i k * A j l * complementaryMinor A i j k l else 0 := by
  classical
  rw [phi_eq_sum]
  have h1 : ∀ π : Equiv.Perm (Fin n), (if Equiv.Perm.sign π = -1 then ∏ i, A i (π i) else 0) =
      ∑ i, ∑ j, if i < j ∧ π j < π i then ∏ h, A h (π h) else 0 := by
    intro π
    rw [← boole_mul, odd_indicator, sum_mul]
    apply sum_congr rfl; intro i _; rw [sum_mul]; apply sum_congr rfl; intro j _
    rw [boole_mul]
  rw [sum_congr rfl (fun π _ => h1 π), sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    have hP : ∀ π : Equiv.Perm (Fin n), ∏ h, A h (π h) =
        A i (π i) * A j (π j) * ∏ h ∈ univ \ ({i, j} : Finset (Fin n)), A h (π h) := by
      intro π
      rw [← Finset.mul_prod_erase univ _ (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩)]
      have : (univ.erase i).erase j = univ \ ({i, j} : Finset (Fin n)) := by
        ext x; simp; tauto
      rw [this]; ring
    have hR : ∀ k l : Fin n, (if i < j ∧ l < k then A i k * A j l * complementaryMinor A i j k l else 0)
        = ∑ π : Equiv.Perm (Fin n), if l < k ∧ π i = k ∧ π j = l then
            A i k * A j l * ∏ h ∈ univ \ ({i, j} : Finset (Fin n)), A h (π h) else 0 := by
      intro k l
      by_cases hlk : l < k
      · rw [if_pos ⟨hij, hlk⟩, complementaryMinor_eq A i j k l hne (ne_of_gt hlk), mul_sum]
        apply sum_congr rfl; intro π _
        by_cases hc : π i = k ∧ π j = l
        · rw [if_pos hc, if_pos ⟨hlk, hc⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.2), mul_zero]
      · rw [if_neg (fun h => hlk h.2)]
        symm; apply sum_eq_zero; intro π _; rw [if_neg (fun h => hlk h.1)]
    simp_rw [hR]
    rw [sum_congr rfl (fun k _ => sum_comm)]
    rw [sum_comm]
    apply sum_congr rfl; intro π _
    rw [sum_eq_single (π i)]
    · rw [sum_eq_single (π j)]
      · by_cases hlt : π j < π i
        · rw [if_pos ⟨hij, hlt⟩, if_pos ⟨hlt, rfl, rfl⟩, hP]
        · rw [if_neg (fun h => hlt h.2), if_neg (fun h => hlt h.1)]
      · intro l _ hl; rw [if_neg (fun h => hl h.2.2.symm)]
      · simp
    · intro k _ hk; apply sum_eq_zero; intro l _; rw [if_neg (fun h => hk h.2.1.symm)]
    · simp
  · rw [sum_eq_zero (fun π _ => if_neg (fun h => hij h.1))]
    symm; apply sum_eq_zero; intro k _; apply sum_eq_zero; intro l _; rw [if_neg (fun h => hij h.1)]


theorem complementaryMinor_eq_zero_of_rank {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (h : A.rank + 3 ≤ n) (i j k l : Fin n) (hij : i ≠ j) :
    complementaryMinor A i j k l = 0 := by
  classical
  unfold complementaryMinor
  simp only
  split_ifs with hc
  · unfold orderedMinor
    by_contra hd
    have hu : IsUnit (A.submatrix ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl)
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    have h1 := Matrix.rank_of_isUnit _ hu
    have h2 := Matrix.rank_submatrix_le A ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl)
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc)
    rw [h1, Fintype.card_fin, card_compl_pair _ _ hij] at h2
    omega
  · rfl

end OPS.MA

namespace OPS
open OddPermSum.Evaluation

theorem phi_eq_zero_of_le_one {R : Type*} [CommRing R] {n : ℕ} (hn : n ≤ 1)
    (A : Matrix (Fin n) (Fin n) R) : phi A = 0 := by
  unfold phi; rw [MA.oddPolynomial_le_one hn]; simp

theorem gradient_eq_zero_of_le_one {R : Type*} [CommRing R] {n : ℕ} (hn : n ≤ 1)
    (A : Matrix (Fin n) (Fin n) R) : gradient A = 0 := by
  unfold OddPermSum.Evaluation.gradient; rw [MA.oddPolynomial_le_one hn]; funext j i; simp


theorem gradient_eq_phi_updateRow {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    gradient A j i = phi (A.updateRow i (Pi.single j 1)) := by
  classical
  rw [MA.gradient_eq_sum, MA.phi_eq_sum]
  apply sum_congr rfl; intro π _
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  have : ∏ h ∈ univ.erase i, (A.updateRow i (Pi.single j 1)) h (π h) = ∏ h ∈ univ.erase i, A h (π h) := by
    apply prod_congr rfl; intro h hh
    rw [Matrix.updateRow_ne (ne_of_mem_erase hh)]
  rw [this, Matrix.updateRow_self]
  by_cases hs : Equiv.Perm.sign π = -1 <;> by_cases hj : π i = j
  · simp [hs, hj]
  · simp [hs, hj, Pi.single_apply]
  · simp [hs]
  · simp [hs]


theorem phi_eq_zero_of_rank {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (h : A.rank + 3 ≤ n) : phi A = 0 := by
  rw [MA.phi_expand]
  apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
  apply sum_eq_zero; intro k _; apply sum_eq_zero; intro l _
  split_ifs with hc
  · rw [MA.complementaryMinor_eq_zero_of_rank A h i j k l (ne_of_lt hc.1), mul_zero]
  · rfl


theorem gradient_eq_zero_of_rank {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (h : A.rank + 4 ≤ n) : gradient A = 0 := by
  funext j i
  rw [gradient_eq_phi_updateRow]
  have := MA.rank_updateRow_le A i (Pi.single j 1)
  exact phi_eq_zero_of_rank _ (by omega)

end OPS

open OddPermSum.Evaluation

theorem solution :
    (∀ (R : Type*) [CommRing R] [CharP R 2] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) R),
      phi A = ∑ i, ∑ j, ∑ k, ∑ l,
        if i < j ∧ l < k then A i k * A j l * complementaryMinor A i j k l else 0) ∧
    (∀ (F : Type*) [Field F] [CharP F 2] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) F), Matrix.rank A + 3 ≤ n → phi A = 0) :=
  ⟨fun _ _ _ _ A => OPS.MA.phi_expand A, fun _ _ _ _ A h => OPS.phi_eq_zero_of_rank A h⟩
