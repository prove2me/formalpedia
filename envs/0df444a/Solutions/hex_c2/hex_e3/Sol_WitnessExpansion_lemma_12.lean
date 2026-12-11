-- Prove2me | solution 1 for WitnessExpansion.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:54:54.582424+00:00
-- url     : https://prove2.me/submissions/39c167d2-424f-4ae9-af02-cd2b9e4576cf

import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix Finset Polynomial FermiCap.Gaussian WitnessExpansion
open scoped BigOperators
noncomputable section

/-! The Jordan–Wigner generators and their ordered monomials. -/

private lemma string_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString A * pauliString B = pauliString (fun j => A j * B j) := by
  ext x y
  simp only [Matrix.mul_apply, pauliString, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k (a : Fin 2) => A k (x k) a * B k a (y k))).symm

private lemma string_one {n : ℕ} :
    pauliString (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [pauliString]
  · simp only [Matrix.one_apply, if_neg h, pauliString]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    apply Finset.prod_eq_zero (mem_univ i)
    simp [hi]

private lemma string_adjoint {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString A)ᴴ = pauliString (fun j => (A j)ᴴ) := by
  ext x y
  simp [pauliString, Matrix.conjTranspose_apply]

private lemma string_neg_at {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin n) (hi : A i = -B i) (h : ∀ j, j ≠ i → A j = B j) :
    pauliString A = -pauliString B := by
  ext x y
  simp only [pauliString, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i)]
  rw [hi, Matrix.neg_apply, neg_mul]
  congr 2
  exact Finset.prod_congr rfl (fun j hj => by rw [h j (Finset.mem_erase.mp hj).1])

private lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliX, Matrix.one_apply]
private lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliY, Matrix.one_apply, Complex.I_mul_I]
private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.one_apply]
private lemma pauliXY : pauliX * pauliY = -(pauliY * pauliX) := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliY]
private lemma pauliXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliZ]
private lemma pauliYZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliY, pauliZ]
private lemma pauliX_adjoint : pauliXᴴ = pauliX := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [pauliX, Matrix.conjTranspose_apply]
private lemma pauliY_adjoint : pauliYᴴ = pauliY := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [pauliY, Matrix.conjTranspose_apply, Complex.conj_I]
private lemma pauliZ_adjoint : pauliZᴴ = pauliZ := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [pauliZ, Matrix.conjTranspose_apply]

private lemma gamma_sq (n : ℕ) (j : Fin (2*n)) : majorana n j * majorana n j = 1 := by
  rw [majorana, string_mul, ← string_one]
  congr 1
  funext k
  split_ifs <;> simp [pauliX_sq, pauliY_sq, pauliZ_sq]

private lemma gamma_adjoint (n : ℕ) (j : Fin (2*n)) : (majorana n j)ᴴ = majorana n j := by
  rw [majorana, string_adjoint]
  congr 1
  funext k
  split_ifs <;> simp [pauliX_adjoint, pauliY_adjoint, pauliZ_adjoint]

private lemma gamma_parity (n : ℕ) (j : Fin (2*n)) :
    majorana n j * parity n = -(parity n * majorana n j) := by
  let i : Fin n := ⟨j.val / 2, by have := j.isLt; omega⟩
  simp only [majorana, parity, string_mul]
  apply string_neg_at _ _ i
  · simp only [i, lt_irrefl, ↓reduceIte]
    split_ifs <;> first | exact pauliXZ | exact pauliYZ
  · intro k hk
    have hki : k.val ≠ j.val / 2 := fun h => hk (Fin.ext h)
    simp [hki]

private lemma parity_sq (n : ℕ) : parity n * parity n = 1 := by
  rw [parity, string_mul, ← string_one]
  simp [pauliZ_sq]

private lemma gamma_anticommute (n : ℕ) {i j : Fin (2*n)} (hij : i ≠ j) :
    majorana n i * majorana n j = -(majorana n j * majorana n i) := by
  suffices h : ∀ (p q : Fin (2*n)), p.val < q.val →
      majorana n p * majorana n q = -(majorana n q * majorana n p) by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · rw [h j i hgt, neg_neg]
  intro p q hpq
  let i : Fin n := ⟨p.val / 2, by have := p.isLt; omega⟩
  simp only [majorana, string_mul]
  apply string_neg_at _ _ i
  · simp only [i, lt_irrefl, ↓reduceIte]
    rcases lt_or_eq_of_le (show p.val / 2 ≤ q.val / 2 by omega) with h | h
    · simp [h]
      split_ifs <;> first | exact pauliXZ | exact pauliYZ
    · have he : p.val % 2 = 0 := by omega
      have ho : q.val % 2 ≠ 0 := by omega
      simp [h, he, ho, pauliXY]
  · intro k hk
    have hk' : k.val ≠ p.val / 2 := fun h => hk (Fin.ext h)
    have hle : p.val / 2 ≤ q.val / 2 := by omega
    simp only [if_neg hk']
    by_cases hkp : k.val < p.val / 2
    · simp [hkp, lt_of_lt_of_le hkp hle]
    · simp [hkp]

private def conjInv {n : ℕ} (U A : Op n) : Op n := U * A * U

private lemma conjInv_mul {n : ℕ} {U : Op n} (hU : U*U=1) (A B : Op n) :
    conjInv U (A*B) = conjInv U A * conjInv U B := by
  simp [conjInv, Matrix.mul_assoc, ← Matrix.mul_assoc U U, hU]

private lemma conjInv_smul {n : ℕ} (U A : Op n) (c : ℂ) :
    conjInv U (c • A) = c • conjInv U A := by
  simp [conjInv]

private lemma conjInv_list {n : ℕ} {U : Op n} (hU : U*U=1)
    (e : Fin (2*n) → ℕ) (l : List (Fin (2*n)))
    (hs : ∀ j ∈ l, conjInv U (majorana n j) = (-1 : ℂ) ^ e j • majorana n j) :
    conjInv U (l.map (majorana n)).prod =
      (-1 : ℂ) ^ (l.map e).sum • (l.map (majorana n)).prod := by
  induction l with
  | nil => simp [conjInv, hU]
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    rw [conjInv_mul hU, hs j (by simp), ih (fun k hk => hs k (by simp [hk])),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma conjInv_gamma (n : ℕ) (i j : Fin (2*n)) :
    conjInv (majorana n i) (majorana n j) =
      (-1 : ℂ) ^ (if j = i then 0 else 1 : ℕ) • majorana n j := by
  by_cases h : j = i
  · subst j
    simp [conjInv, gamma_sq]
  · simp only [conjInv, if_neg h, pow_one, neg_smul, one_smul]
    rw [gamma_anticommute n (Ne.symm h), neg_mul, Matrix.mul_assoc, gamma_sq, mul_one]

private lemma conjInv_majProd (n : ℕ) (i : Fin (2*n)) (S : Finset (Fin (2*n))) :
    conjInv (majorana n i) (majProd n S) =
      (-1 : ℂ) ^ (S.erase i).card • majProd n S := by
  unfold majProd
  rw [conjInv_list (gamma_sq n i) (fun j => if j = i then 0 else 1) _
    (fun j _ => conjInv_gamma n i j)]
  congr 2
  change ((Multiset.ofList (S.sort (· ≤ ·))).map _).sum = _
  rw [Finset.sort_eq, ← Finset.sum_eq_multiset_sum]
  simp only [show (fun j : Fin (2*n) => if j = i then (0 : ℕ) else 1) =
    (fun j => if j ≠ i then 1 else 0) by funext j; by_cases h : j = i <;> simp [h], sum_boole,
    Finset.filter_ne', Nat.cast_id]

private lemma conjInv_parity_majProd (n : ℕ) (S : Finset (Fin (2*n))) :
    conjInv (parity n) (majProd n S) = (-1 : ℂ)^S.card • majProd n S := by
  unfold majProd
  rw [conjInv_list (parity_sq n) (fun _ => 1) _]
  · simp
  · intro j _
    rw [conjInv, show parity n * majorana n j = -(majorana n j * parity n) by
      rw [gamma_parity, neg_neg], neg_mul, Matrix.mul_assoc, parity_sq, mul_one]
    simp

private lemma listProd_unitary (n : ℕ) (l : List (Fin (2*n))) :
    (l.map (majorana n)).prodᴴ * (l.map (majorana n)).prod = 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, gamma_adjoint]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (majorana n j), gamma_sq, one_mul, ih]

private lemma listProd_adjoint (n : ℕ) (l : List (Fin (2*n))) (hl : l.Nodup) :
    (l.map (majorana n)).prodᴴ = (-1 : ℂ) ^ (l.length.choose 2) • (l.map (majorana n)).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.mp hl
    let P := (l.map (majorana n)).prod
    have hc : conjInv (majorana n j) P = (-1 : ℂ)^l.length • P := by
      rw [conjInv_list (gamma_sq n j) (fun _ => 1) _]
      · simp [P]
      · intro i hi
        have hne : i ≠ j := fun he => hj (he ▸ hi)
        rw [conjInv_gamma, if_neg hne]
    have hcomm : P * majorana n j = (-1 : ℂ)^l.length • (majorana n j * P) := by
      have hh := congrArg (fun A : Op n => majorana n j * A) hc
      simpa only [conjInv, ← Matrix.mul_assoc,
        gamma_sq, one_mul, Matrix.mul_smul] using hh
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, gamma_adjoint,
      ih hl', Matrix.smul_mul, List.length_cons]
    change (-1 : ℂ) ^ l.length.choose 2 • (P * majorana n j) = _
    rw [hcomm, smul_smul, ← pow_add, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private lemma herm_adjoint (n : ℕ) (S : Finset (Fin (2*n))) : (majHerm n S)ᴴ = majHerm n S := by
  unfold majHerm majProd
  rw [Matrix.conjTranspose_smul, listProd_adjoint n _ (Finset.sort_nodup _ _), Finset.length_sort,
    Nat.choose_two_right, smul_smul]
  congr 1
  rw [star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← mul_pow]
  simp

private lemma herm_sq (n : ℕ) (S : Finset (Fin (2*n))) : majHerm n S * majHerm n S = 1 := by
  have h : (majHerm n S)ᴴ * majHerm n S = 1 := by
    unfold majHerm
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    unfold majProd
    rw [listProd_unitary, star_pow, ← mul_pow]
    simp [Complex.conj_I, Complex.I_mul_I]
  rwa [herm_adjoint] at h

private lemma conjInv_herm_gamma (n : ℕ) (i : Fin (2*n)) (S : Finset (Fin (2*n))) :
    conjInv (majorana n i) (majHerm n S) = (-1 : ℂ) ^ (S.erase i).card • majHerm n S := by
  rw [majHerm, conjInv_smul, conjInv_majProd, smul_smul, smul_smul, mul_comm]

private lemma conjInv_herm_parity (n : ℕ) (S : Finset (Fin (2*n))) :
    conjInv (parity n) (majHerm n S) = (-1 : ℂ) ^ S.card • majHerm n S := by
  rw [majHerm, conjInv_smul, conjInv_parity_majProd, smul_smul, smul_smul, mul_comm]

private lemma trace_conjInv {n : ℕ} {U : Op n} (hU : U*U=1) (A : Op n) :
    (conjInv U A).trace = A.trace := by
  rw [conjInv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]

/-! Trace orthogonality and expansion in the Majorana basis. -/

private lemma trace_pair_zero_of_sign {n : ℕ} {U M N : Op n} (hU : U*U=1) {k l : ℕ}
    (hM : conjInv U M = (-1 : ℂ)^k • M) (hN : conjInv U N = (-1 : ℂ)^l • N)
    (hod : Odd (k+l)) : (M*N).trace = 0 := by
  have ht := trace_conjInv hU (M*N)
  rw [conjInv_mul hU, hM, hN, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
    hod.neg_pow, one_pow, neg_smul, one_smul, Matrix.trace_neg] at ht
  linear_combination -ht / 2

private lemma trace_herm_pair (n : ℕ) (S T : Finset (Fin (2*n))) :
    (majHerm n S * majHerm n T).trace = if S = T then (2:ℂ)^n else 0 := by
  classical
  split_ifs with he
  · subst T
    rw [herm_sq, Matrix.trace_one]
    simp [Qubits]
  · by_cases hp : Odd (S.card+T.card)
    · exact trace_pair_zero_of_sign (parity_sq n) (conjInv_herm_parity n S)
        (conjInv_herm_parity n T) hp
    · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
        simpa only [Finset.ext_iff, not_forall] using he
      apply trace_pair_zero_of_sign (gamma_sq n i) (conjInv_herm_gamma n i S)
        (conjInv_herm_gamma n i T)
      rw [Nat.odd_iff] at hp ⊢
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T
      · exact (hi (iff_of_true hs ht)).elim
      · rw [card_erase_of_mem hs, erase_eq_of_notMem ht]
        have := card_pos.mpr ⟨i, hs⟩
        omega
      · rw [card_erase_of_mem ht, erase_eq_of_notMem hs]
        have := card_pos.mpr ⟨i, ht⟩
        omega
      · exact (hi (iff_of_false hs ht)).elim

private lemma trace_sum_herm (n : ℕ) (A : Op n) :
    A = ∑ T : Finset (Fin (2*n)), (((majHerm n T * A).trace) / (2 : ℂ)^n) • majHerm n T := by
  classical
  have hlin : LinearIndependent ℂ (majHerm n) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha S
    have hh := congrArg (fun B : Op n => (majHerm n S * B).trace) ha
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      trace_herm_pair, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true,
      mul_zero, Matrix.trace_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ (by norm_num))
  have hdim : Fintype.card (Finset (Fin (2*n))) = Module.finrank ℂ (Op n) := by
    rw [Module.finrank_matrix]
    simp [Qubits, pow_add, two_mul]
  let b := basisOfLinearIndependentOfCardEqFinrank hlin hdim
  have hb : ∀ s, b s = majHerm n s := by intro s; simp [b]
  have hA : (∑ T, b.repr A T • b T) = A := b.sum_repr A
  have hcoeff (T : Finset (Fin (2*n))) : b.repr A T = (majHerm n T * A).trace / (2 : ℂ)^n := by
    apply (eq_div_iff (pow_ne_zero _ (by norm_num))).mpr
    conv_rhs => rw [← hA]
    simp [hb, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, trace_herm_pair,
      mul_ite, Finset.sum_ite_eq]
  refine hA.symm.trans (Finset.sum_congr rfl ?_)
  intro T _
  rw [hb, hcoeff]

private lemma gamma_conj_even (n : ℕ) (i : Fin (2*n)) (T : Finset (Fin (2*n)))
    (hT : Even T.card) :
    conjInv (majorana n i) (majHerm n T) = (-1 : ℂ) ^ (if i ∈ T then 1 else 0 : ℕ) • majHerm n T := by
  rw [conjInv_herm_gamma]
  congr 1
  by_cases hi : i ∈ T
  · rw [card_erase_of_mem hi, if_pos hi, pow_one]
    have ht := card_pos.mpr ⟨i, hi⟩
    have hd := hT.two_dvd
    have he : Odd (T.card-1) := Nat.odd_iff.mpr (by omega)
    simp [he.neg_pow]
  · rw [erase_eq_of_notMem hi, if_neg hi]
    simp [hT.neg_pow]

private lemma list_conj_even (n : ℕ) (l : List (Fin (2*n))) (T : Finset (Fin (2*n)))
    (hT : Even T.card) :
    (l.map (majorana n)).prod * majHerm n T * (l.map (majorana n)).prodᴴ =
      (-1 : ℂ) ^ (l.map (fun i => if i ∈ T then 1 else 0)).sum • majHerm n T := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, conjTranspose_mul, gamma_adjoint, pow_add]
    let G := majorana n i
    let P := (l.map (majorana n)).prod
    calc
      G * P * majHerm n T * (Pᴴ * G) = conjInv G (P * majHerm n T * Pᴴ) := by
        simp only [conjInv, Matrix.mul_assoc]
      _ = _ := by
        rw [ih, conjInv_smul, gamma_conj_even n i T hT, smul_smul, mul_comm]

private lemma herm_conj_even (n : ℕ) (S T : Finset (Fin (2*n))) (hT : Even T.card) :
    conjInv (majHerm n S) (majHerm n T) = (-1 : ℂ) ^ (S ∩ T).card • majHerm n T := by
  have hf : ∀ c : ℂ, star c * c = 1 → ∀ P A : Op n,
      (c • P) * A * (c • P)ᴴ = P*A*Pᴴ := by
    intro c hc P A
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c (star c), hc, one_smul]
  let c := (-Complex.I) ^ (S.card * (S.card - 1) / 2)
  have hc : star c * c = 1 := by
    change star ((-Complex.I) ^ _) * (-Complex.I) ^ _ = 1
    rw [star_pow, ← mul_pow]
    simp [Complex.conj_I, Complex.I_mul_I]
  unfold conjInv
  conv_lhs => arg 2; rw [← herm_adjoint n S]
  change (c • majProd n S) * majHerm n T * (c • majProd n S)ᴴ = _
  rw [hf c hc, majProd, list_conj_even _ _ _ hT]
  congr 2
  change ((Multiset.ofList (S.sort (· ≤ ·))).map (fun i => if i ∈ T then (1 : ℕ) else 0)).sum = _
  rw [Finset.sort_eq, ← Finset.sum_eq_multiset_sum, sum_boole]
  congr 1

private lemma trace_proj (n : ℕ) (v : Qubits n → ℂ) (hv : IsUnitVec v) :
    (proj v).trace = 1 := by
  simpa [proj, Matrix.trace_vecMulVec, IsUnitVec, dotProduct_comm] using hv

private lemma trace_proj_sandwich (n : ℕ) (v : Qubits n → ℂ) (M : Op n) :
    (M * proj v * M * proj v).trace = ((M * proj v).trace)^2 := by
  have he : M * proj v = vecMulVec (M *ᵥ v) (star v) := mul_vecMulVec _ _ _
  rw [Matrix.mul_assoc (M * proj v) M (proj v), he, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, pow_two,
    dotProduct_comm (star v)]

private lemma herm_trace_real (n : ℕ) (v : Qubits n → ℂ) (S : Finset (Fin (2*n))) :
    (((majHerm n S * proj v).trace.re : ℝ) : ℂ) = (majHerm n S * proj v).trace := by
  have h : star ((majHerm n S * proj v).trace) = (majHerm n S * proj v).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, herm_adjoint,
      show (proj v)ᴴ = proj v by simp [proj, Matrix.conjTranspose_vecMulVec], Matrix.trace_mul_comm]
  have him : (majHerm n S * proj v).trace.im = 0 := Complex.conj_eq_iff_im.mp h
  exact Complex.ext rfl (by simpa using him.symm)

private def purityWeight (n : ℕ) (A : Op n) (S : Finset (Fin (2*n))) : ℝ :=
  ((majHerm n S * A).trace.re)^2

private lemma parity_invariant {n : ℕ} {A : Op n} (hp : A * parity n = parity n * A) :
    conjInv (parity n) A = A := by
  rw [conjInv, ← hp, Matrix.mul_assoc, parity_sq, mul_one]

private lemma trace_odd_zero (n : ℕ) {A : Op n} (hp : A * parity n = parity n * A)
    (T : Finset (Fin (2*n))) (hT : Odd T.card) : (majHerm n T * A).trace = 0 :=
  trace_pair_zero_of_sign (parity_sq n) (conjInv_herm_parity n T)
    (show conjInv (parity n) A = (-1 : ℂ)^0 • A by simpa using parity_invariant hp) (by simpa using hT)

/-- The Majorana weights of a fixed-parity pure state are self-dual under the subset character transform. -/
private lemma purity_fourier (n : ℕ) (A : Op n) (hA : IsFixedParityPure n A)
    (S : Finset (Fin (2*n))) :
    (2 : ℝ)^n * purityWeight n A S =
      ∑ T : Finset (Fin (2*n)), (-1 : ℝ)^(S ∩ T).card * purityWeight n A T := by
  obtain ⟨⟨v, hv, rfl⟩, hp⟩ := hA
  have hterm (T : Finset (Fin (2*n))) :
      ((majHerm n T * proj v).trace / (2 : ℂ)^n) *
        (conjInv (majHerm n S) (majHerm n T) * proj v).trace =
      ((-1 : ℂ)^(S ∩ T).card * (purityWeight n (proj v) T : ℂ)) / (2 : ℂ)^n := by
    by_cases hT : Even T.card
    · rw [herm_conj_even n S T hT, smul_mul, trace_smul, smul_eq_mul]
      simp only [purityWeight, Complex.ofReal_pow, herm_trace_real]
      ring
    · have hz := trace_odd_zero n hp T (Nat.not_even_iff_odd.mp hT)
      simp [hz, purityWeight]
  have hs : (purityWeight n (proj v) S : ℂ) =
      (conjInv (majHerm n S) (proj v) * proj v).trace := by
    rw [conjInv, trace_proj_sandwich]
    simp [purityWeight, herm_trace_real]
  conv_rhs at hs => arg 1; arg 1; arg 2; rw [trace_sum_herm n (proj v)]
  simp only [conjInv, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at hs
  simp only [conjInv] at hterm
  simp_rw [hterm, ← Finset.sum_div] at hs
  have hn : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have he := (eq_div_iff hn).mp hs
  apply Complex.ofReal_injective
  push_cast
  rw [mul_comm]
  exact he

/-! Polynomial factorization under the two reflections. -/

private lemma poly_eq_of_eval (p q : ℝ[X]) (h : ∀ x : ℝ, p.eval x = q.eval x) : p = q := by
  apply eq_of_infinite_eval_eq
  simpa [h] using (Set.infinite_univ : (Set.univ : Set ℝ).Infinite)

private lemma coeff_comp_neg (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1) ^ k * p.coeff k := by
  have hn : (-X : ℝ[X]) = C (-1) * X := by simp
  rw [hn]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp_rw [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
    ← C_pow, ← mul_assoc, ← C_mul, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < p.natDegree + 1
  · simp [hk, mul_comm]
  · simp [hk, coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by omega)]

private lemma reflection_factor (p : ℝ[X]) (a : ℝ)
    (h : ∀ x : ℝ, p.eval (a - x) = p.eval x) :
    ∃ q : ℝ[X], q.natDegree * 2 = p.natDegree ∧
      ∀ x : ℝ, p.eval x = q.eval (x * (a - x)) := by
  let b := a / 2
  let shifted := p.comp (X + C b)
  have hshift : shifted.comp (-X) = shifted := by
    apply poly_eq_of_eval
    intro x
    simp only [shifted, eval_comp, eval_neg, eval_X, eval_add, eval_C]
    rw [show -x + b = a - (x + b) by dsimp [b]; ring]
    exact h (x+b)
  have hexpand : expand ℝ 2 (shifted.contract 2) = shifted := by
    ext k
    rw [coeff_expand (by decide : 0 < 2)]
    split_ifs with hk
    · rw [coeff_contract (by decide : 2 ≠ 0), Nat.div_mul_cancel hk]
    · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
      have hh := congrArg (fun t : ℝ[X] => t.coeff k) hshift
      rw [coeff_comp_neg, hodd.neg_pow, one_pow] at hh
      linarith
  let H := shifted.contract 2
  let q := H.comp (C (b ^ 2) - X)
  have hdeg (c : ℝ) : (C c - X : ℝ[X]).natDegree = 1 := by
    rw [← natDegree_neg, neg_sub, natDegree_X_sub_C]
  refine ⟨q, ?_, ?_⟩
  · have hh := congrArg natDegree hexpand
    have hs : (X + C b : ℝ[X]).natDegree = 1 := by
      rw [← sub_neg_eq_add, ← C_neg, natDegree_X_sub_C]
    simpa [q, H, shifted, natDegree_expand, natDegree_comp, hdeg, hs, Nat.mul_comm, ← map_pow] using hh
  · intro x
    have hh := congrArg (eval (x - b)) hexpand
    simp only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, shifted, eval_add, eval_C] at hh
    rw [show x - b + b = x by ring] at hh
    simp only [q, H, eval_comp, eval_sub, eval_C, eval_X]
    rw [← hh]
    congr 1
    dsimp [b]
    ring

private def binaryForm (n : ℕ) (B : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), B j * x ^ (n - j) * y ^ j

private lemma binaryForm_scale (n : ℕ) (B : ℕ → ℝ) (a x y : ℝ) :
    binaryForm n B (a*x) (a*y) = a^n * binaryForm n B x y := by
  simp only [binaryForm, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using hj
  have hpow : a^n = a^(n-j)*a^j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [mul_pow, mul_pow, hpow]
  -- Put the common homogeneous factor first on both sides.
  ring

private lemma binaryForm_expansion (n : ℕ) (B : ℕ → ℝ) (h0 : B 0 = 1)
    (hadamard : ∀ x y : ℝ,
      binaryForm n B ((x+y)^2/2) ((x-y)^2/2) = binaryForm n B (x^2) (y^2)) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧
      (∑ j ∈ range (n+1), C (B j) * X^j) =
        ∑ j ∈ range (n/4+1), C (c j) * (1+X)^(n-4*j) * (X*(1-X)^2)^j := by
  let p : ℝ[X] := ∑ j ∈ range (n+1), C (B j) * (1-X)^(n-j) * X^j
  have hp (t : ℝ) : p.eval t = binaryForm n B (1-t) t := by simp [p, binaryForm, eval_finsetSum]
  have hpdeg : p.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' : j ≤ n := by simpa using hj
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le natDegree_pow_le).trans
    have hdeg : (1-X : ℝ[X]).natDegree = 1 := by
      rw [← C_1, ← natDegree_neg, neg_sub, natDegree_X_sub_C]
    simp [hdeg, Nat.sub_add_cancel hj']
  have hswap (x y : ℝ) : binaryForm n B (x^2) (y^2) = binaryForm n B (y^2) (x^2) := by
    have hx := hadamard x (-y)
    rw [neg_sq] at hx
    rw [← hx, ← (show binaryForm n B ((y + -x)^2/2) ((y - -x)^2/2) = binaryForm n B (y^2) (x^2) by simpa only [neg_sq] using hadamard y (-x))]
    congr 1 <;> ring
  have hpSym : ∀ t : ℝ, p.eval (1-t) = p.eval t := by
    have h : p.comp (1-X) = p := by
      apply eq_of_infinite_eval_eq
      apply (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono
      intro t ht
      change t ∈ Set.Ioo (0 : ℝ) 1 at ht
      change (p.comp (1-X)).eval t = p.eval t
      simp only [eval_comp, eval_sub, eval_one, eval_X, hp]
      simpa only [Real.sq_sqrt ht.1.le, Real.sq_sqrt (by linarith [ht.2] : 0 ≤ 1-t),
        show 1-(1-t) = t by ring] using hswap (Real.sqrt t) (Real.sqrt (1-t))
    intro t
    simpa using congrArg (eval t) h
  obtain ⟨q, hqdeg, hq⟩ := reflection_factor p 1 hpSym
  have hqSym : ∀ t : ℝ, q.eval (1/4-t) = q.eval t := by
    have h : q.comp (C (1/4)-X) = q := by
      apply eq_of_infinite_eval_eq
      apply (Set.Ioo_infinite (show (0 : ℝ) < 1/4 by norm_num)).mono
      intro t ht
      change t ∈ Set.Ioo (0 : ℝ) (1/4) at ht
      let d := Real.sqrt (1-4*t)
      have hd : d^2 = 1-4*t := Real.sq_sqrt (by linarith [ht.2])
      have hd0 : 0 ≤ d := Real.sqrt_nonneg _
      have hd1 : d ≤ 1 := by nlinarith [ht.1, sq_nonneg (d-1)]
      let x := Real.sqrt ((1+d)/2)
      let y := Real.sqrt ((1-d)/2)
      have hx : x^2 = (1+d)/2 := Real.sq_sqrt (by linarith)
      have hy : y^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
      have hs : x^2+y^2 = 1 := by linarith
      have ht' : y^2*(1-y^2) = t := by rw [hy]; nlinarith
      have huv : (x+y)^2/2 = 1-(x-y)^2/2 := by nlinarith
      have hspec : ((x-y)^2/2)*(1-(x-y)^2/2) = 1/4-t := by
        rw [← huv]
        calc
          _ = (x^2-y^2)^2/4 := by ring
          _ = _ := by rw [hx, hy]; nlinarith
      change (q.comp (C (1/4)-X)).eval t = q.eval t
      simp only [eval_comp, eval_sub, eval_C, eval_X]
      rw [← hspec, ← hq, ← ht', ← hq, hp, hp, ← huv, hadamard,
        show 1-y^2 = x^2 by linarith]
    intro t
    simpa using congrArg (eval t) h
  obtain ⟨r, hrdeg, hr⟩ := reflection_factor q (1/4) hqSym
  let R := r.comp (X * C (1/4))
  have hR (u : ℝ) : R.eval u = r.eval (u / 4) := by rw [show u / 4 = u * (1/4) by ring]; simp only [R, eval_comp, eval_mul, eval_X, eval_C]
  have hRdeg : R.natDegree < n/4+1 := by
    have hX : (X * C (1/4) : ℝ[X]).natDegree ≤ 1 := by
      simpa only [natDegree_X, natDegree_C, add_zero] using (natDegree_mul_le (p := (X : ℝ[X])) (q := C (1/4)))
    have hR' := (natDegree_comp_le (p := r) (q := X * C (1/4))).trans
      (Nat.mul_le_mul_left r.natDegree hX)
    change R.natDegree ≤ r.natDegree * 1 at hR'
    omega
  refine ⟨R.coeff, ?_, ?_⟩
  · have hB : binaryForm n B 1 0 = B 0 := by simp [binaryForm, sum_range_succ', zero_pow]
    rw [coeff_zero_eq_eval_zero, hR]
    have he := (hq 0).trans (hr (0 * (1 - 0)))
    simpa [hp, hB, h0] using he.symm
  · apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0 : ℝ)).mono
    intro z hz
    have ha : 1+z ≠ 0 := by have := Set.mem_Ioi.mp hz; linarith
    let t := z/(1+z)
    have ht₀ : (1+z)*(1-t) = 1 := by dsimp [t]; field_simp; ring
    have ht₁ : (1+z)*t = z := by dsimp [t]; field_simp
    have ht₂ : t*(1-t)*(1/4-t*(1-t)) = (z*(1-z)^2/(1+z)^4)/4 := by
      dsimp [t]
      field_simp
      ring
    have hval : (∑ j ∈ range (n+1), C (B j)*X^j).eval z = (1+z)^n * p.eval t := by
      rw [hp, ← binaryForm_scale, ht₀, ht₁]
      simp [binaryForm, eval_finsetSum]
    change (∑ j ∈ range (n+1), C (B j)*X^j).eval z = _
    rw [hval, hq, hr, ht₂, ← hR]
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' hRdeg]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one, eval_sub, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : 4*j ≤ n := by rw [mem_range] at hj; omega
    have hpows : (1+z)^n = (1+z)^(n-4*j) * ((1+z)^4)^j := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hj']
    rw [hpows, div_pow]
    field_simp

/-! Collecting the character transform by subset cardinality gives the Hadamard symmetry. -/

private def weightSum (n : ℕ) (A : Op n) (x y : ℝ) : ℝ :=
  ∑ S : Finset (Fin (2*n)), purityWeight n A S * x^(2*n-S.card) * y^S.card

private lemma sector_weight_sum (n : ℕ) (A : Op n) (hp : A * parity n = parity n * A) (x y : ℝ) :
    weightSum n A x y = binaryForm n (fun j => sectorPurity n j A) (x^2) (y^2) := by
  classical
  let f (S : Finset (Fin (2*n))) := purityWeight n A S * x^(2*n-S.card) * y^S.card
  let es := (univ : Finset (Finset (Fin (2*n)))).filter (fun S => Even S.card)
  have hsum : (∑ S, f S) = ∑ S ∈ es, f S := by
    rw [show es = _ by rfl, sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases hS : Even S.card
    · simp [hS]
    · simp [hS, f, purityWeight, trace_odd_zero n hp S (Nat.not_even_iff_odd.mp hS)]
  have hmap : ∀ S ∈ es, S.card/2 ∈ range (n+1) := by
    intro S _
    have hs := card_le_univ S
    simp only [Fintype.card_fin] at hs
    rw [mem_range]
    omega
  have hfib (j : ℕ) : (es.filter fun S => S.card/2 = j) = (univ : Finset (Fin (2*n))).powersetCard (2*j) := by
    ext S
    simp only [es, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    rw [even_iff_two_dvd]
    omega
  change (∑ S, f S) = _
  rw [hsum, ← sum_fiberwise_of_maps_to hmap f, binaryForm]
  apply sum_congr rfl
  intro j hj
  rw [hfib, sectorPurity, Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro S hS
  have hc := (mem_powersetCard.mp hS).2
  have hj' : j ≤ n := by simpa using hj
  simp only [f, purityWeight, hc, ← pow_mul]
  rw [show 2*n-2*j = 2*(n-j) by omega]

private lemma sum_character (n : ℕ) (T : Finset (Fin (2*n))) (x y : ℝ) :
    (∑ S : Finset (Fin (2*n)), (-1 : ℝ)^(S ∩ T).card * x^(2*n-S.card) * y^S.card) =
      (x+y)^(2*n-T.card) * (x-y)^T.card := by
  classical
  let e (i : Fin (2*n)) : ℝ := if i ∈ T then -1 else 1
  have hexpand := Fintype.prod_add (fun i => e i*y) (fun _ => x)
  simp only [prod_mul_distrib, prod_const, card_compl, Fintype.card_fin] at hexpand
  have hprod : (∏ i : Fin (2*n), (e i*y+x)) = (x+y)^(2*n-T.card) * (x-y)^T.card := by
    have he (i : Fin (2*n)) : e i*y+x = if i ∈ T then x-y else x+y := by
      by_cases hi : i ∈ T <;> simp [e, hi] <;> ring
    simp_rw [he]
    rw [Finset.prod_ite]
    simp only [prod_const, filter_mem_eq_inter, univ_inter, ← compl_filter, card_compl, Fintype.card_fin]
    ring
  rw [← hprod]
  rw [hexpand]
  apply sum_congr rfl
  intro S _
  rw [show (∏ i ∈ S, e i) = (-1 : ℝ)^(S ∩ T).card by
    simp [e, prod_const]]
  ring

private lemma weight_hadamard (n : ℕ) (A : Op n) (hA : IsFixedParityPure n A) (x y : ℝ) :
    weightSum n A (x+y) (x-y) = (2 : ℝ)^n * weightSum n A x y := by
  symm
  unfold weightSum
  simp only [mul_sum, ← mul_assoc, purity_fourier n A hA, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [mul_assoc (purityWeight n A T), ← sum_character]
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring

private lemma sector_hadamard (n : ℕ) (A : Op n) (hA : IsFixedParityPure n A) (x y : ℝ) :
    binaryForm n (fun j => sectorPurity n j A) ((x+y)^2/2) ((x-y)^2/2) =
      binaryForm n (fun j => sectorPurity n j A) (x^2) (y^2) := by
  have h := weight_hadamard n A hA x y
  rw [sector_weight_sum n A hA.2, sector_weight_sum n A hA.2] at h
  have hs : ((x+y)^2/2) = 2⁻¹ * (x+y)^2 := by ring
  rw [hs, show (x-y)^2/2 = 2⁻¹*(x-y)^2 by ring, binaryForm_scale, h, ← mul_assoc,
    ← mul_pow]
  norm_num

private lemma sector_zero (n : ℕ) (A : Op n) (hA : IsFixedParityPure n A) :
    sectorPurity n 0 A = 1 := by
  obtain ⟨⟨v, hv, rfl⟩, _⟩ := hA
  simp [sectorPurity, majHerm, majProd, powersetCard_zero, trace_proj n v hv]

/-- The sector-purity generating polynomial is a sum of homogeneous invariants. -/
theorem solution (n : ℕ) (_hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧
      genB n ψ = ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j :=
  binaryForm_expansion n (fun j => sectorPurity n j ψ) (sector_zero n ψ hψ)
    (sector_hadamard n ψ hψ)
