-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.tensoring_packings
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:41:34.103362+00:00
-- url     : https://prove2.me/submissions/3ddfeb69-0210-4fa3-a3fc-934c0dc7d6d8

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_e1415074

/-! ## Keys -/

def keyPair (p q : ℕ) (k k' : Key) : Key := (k.1 ++ k'.1, k.2.1 * p + k'.2.1, k.2.2 * q + k'.2.2)
def keyFst (m p q : ℕ) (k : Key) : Key := (k.1.take m, k.2.1 / p, k.2.2 / q)
def keySnd (m p q : ℕ) (k : Key) : Key := (k.1.drop m, k.2.1 % p, k.2.2 % q)

lemma div_pair {i i' p : ℕ} (h : i' < p) : (i * p + i') / p = i := by
  have hp : 0 < p := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add]

lemma mod_pair {i i' p : ℕ} (h : i' < p) : (i * p + i') % p = i' := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

lemma pair_nat_eq {i i' j j' p : ℕ} (hi : i' < p) (hj : j' < p) :
    i * p + i' = j * p + j' ↔ i = j ∧ i' = j' := by
  constructor
  · intro h
    have h1 := congrArg (· / p) h
    have h2 := congrArg (· % p) h
    simp only [div_pair hi, div_pair hj] at h1
    simp only [mod_pair hi, mod_pair hj] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma idx_lt {i a j b : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul] at this
  omega

lemma keyFst_pair {m p q : ℕ} {k k' : Key} (hl : k.1.length = m) (h1 : k'.2.1 < p)
    (h2 : k'.2.2 < q) : keyFst m p q (keyPair p q k k') = k := by
  obtain ⟨l, i, j⟩ := k
  simp only [keyFst, keyPair, List.take_left' hl, div_pair h1, div_pair h2]

lemma keySnd_pair {m p q : ℕ} {k k' : Key} (hl : k.1.length = m) (h1 : k'.2.1 < p)
    (h2 : k'.2.2 < q) : keySnd m p q (keyPair p q k k') = k' := by
  obtain ⟨l', i', j'⟩ := k'
  simp only [keySnd, keyPair, List.drop_left' hl, mod_pair h1, mod_pair h2]

lemma pair_fst_snd (m p q : ℕ) (k : Key) : keyPair p q (keyFst m p q k) (keySnd m p q k) = k := by
  obtain ⟨l, i, j⟩ := k
  simp only [keyPair, keyFst, keySnd, List.take_append_drop, Nat.div_add_mod']

lemma mem_cK {m : ℕ} {I : Finset (Exponent m)} {p q : ℕ} {k : Key}
    (hk : k ∈ coefficientKeys I p q) : k.1.length = m ∧ k.2.1 < p ∧ k.2.2 < q := by
  simp only [coefficientKeys, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hk
  obtain ⟨⟨⟨u, i⟩, j⟩, ⟨⟨_, hi⟩, hj⟩, rfl⟩ := hk
  exact ⟨List.length_ofFn, hi, hj⟩

lemma mem_cK_iff {m : ℕ} {I : Finset (Exponent m)} {p q : ℕ} {k : Key} :
    k ∈ coefficientKeys I p q ↔ (∃ u ∈ I, List.ofFn u = k.1) ∧ k.2.1 < p ∧ k.2.2 < q := by
  obtain ⟨l, i, j⟩ := k
  simp only [coefficientKeys, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨u, i', j', ⟨⟨hu, hi⟩, hj⟩, rfl, rfl, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, hi, hj⟩
  · rintro ⟨⟨u, hu, rfl⟩, hi, hj⟩
    exact ⟨u, i, j, ⟨⟨hu, hi⟩, hj⟩, rfl, rfl, rfl⟩

lemma cK_tensor {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n)) (p q p' q' : ℕ) :
    coefficientKeys (tensorSupport I J) (p * p') (q * q') =
      (coefficientKeys I p q ×ˢ coefficientKeys J p' q').image
        (fun kk => keyPair p' q' kk.1 kk.2) := by
  ext k
  rw [mem_cK_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, hek⟩, hi, hj⟩
    simp only [tensorSupport, Finset.mem_image, Finset.mem_product, Prod.exists] at he
    obtain ⟨u, v, ⟨hu, hv⟩, rfl⟩ := he
    have hp' : 0 < p' := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    have hq' : 0 < q' := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
    refine ⟨((List.ofFn u, k.2.1 / p', k.2.2 / q'), (List.ofFn v, k.2.1 % p', k.2.2 % q')),
      Finset.mem_product.mpr ⟨mem_cK_iff.mpr ⟨⟨u, hu, rfl⟩, ?_, ?_⟩,
        mem_cK_iff.mpr ⟨⟨v, hv, rfl⟩, Nat.mod_lt _ hp', Nat.mod_lt _ hq'⟩⟩, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hp').mpr hi
    · exact (Nat.div_lt_iff_lt_mul hq').mpr hj
    · obtain ⟨l, i, j⟩ := k
      simp only [keyPair, Nat.div_add_mod']
      simp only at hek
      rw [← hek, show appendExponent u v = Fin.append u v from rfl, List.ofFn_fin_append]
  · rintro ⟨⟨k₁, k₂⟩, hkk, rfl⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hkk
    obtain ⟨⟨u, hu, hu'⟩, hi, hj⟩ := mem_cK_iff.mp h₁
    obtain ⟨⟨v, hv, hv'⟩, hi', hj'⟩ := mem_cK_iff.mp h₂
    refine ⟨⟨appendExponent u v, ?_, ?_⟩, idx_lt hi hi', idx_lt hj hj'⟩
    · simp only [tensorSupport, Finset.mem_image, Finset.mem_product, Prod.exists]
      exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
    · simp only [keyPair]
      rw [← hu', ← hv', show appendExponent u v = Fin.append u v from rfl, List.ofFn_fin_append]

/-! ## Roles -/

structure Role where
  K : SelectedProduct → Finset Key
  d1 : SelectedProduct → ℕ
  d2 : SelectedProduct → ℕ
  hmem : ∀ P k, k ∈ K P → k.1.length = P.shape.numVars ∧ k.2.1 < d1 P ∧ k.2.2 < d2 P
  hten : ∀ P Q, K (P.tensor Q) = (K P ×ˢ K Q).image (fun kk => keyPair (d1 Q) (d2 Q) kk.1 kk.2)

lemma p_tensor (P Q : SelectedProduct) : (P.tensor Q).p = P.p * Q.p := by
  simp [SelectedProduct.tensor, SelectedProduct.p]
lemma q_tensor (P Q : SelectedProduct) : (P.tensor Q).q = P.q * Q.q := by
  simp [SelectedProduct.tensor, SelectedProduct.q]
lemma r_tensor (P Q : SelectedProduct) : (P.tensor Q).r = P.r * Q.r := by
  simp [SelectedProduct.tensor, SelectedProduct.r]

@[reducible] noncomputable def leftR : Role where
  K := SelectedProduct.leftKeys
  d1 := SelectedProduct.p
  d2 := SelectedProduct.q
  hmem := fun _ _ hk => mem_cK hk
  hten := fun P Q => by
    simp only [SelectedProduct.leftKeys, p_tensor, q_tensor]
    exact cK_tensor _ _ _ _ _ _

@[reducible] noncomputable def rightR : Role where
  K := SelectedProduct.rightKeys
  d1 := SelectedProduct.q
  d2 := SelectedProduct.r
  hmem := fun _ _ hk => mem_cK hk
  hten := fun P Q => by
    simp only [SelectedProduct.rightKeys, q_tensor, r_tensor]
    exact cK_tensor _ _ _ _ _ _

@[reducible] noncomputable def outR : Role where
  K := SelectedProduct.outputKeys
  d1 := SelectedProduct.p
  d2 := SelectedProduct.r
  hmem := fun _ _ hk => mem_cK hk
  hten := fun P Q => by
    simp only [SelectedProduct.outputKeys, p_tensor, r_tensor]
    exact cK_tensor _ _ _ _ _ _


/-! ## Tensor task lists -/

lemma tensor_cons (P : SelectedProduct) (T T' : Tasks) :
    tensorTasks (P :: T) T' = T'.map (fun Q => P.tensor Q) ++ tensorTasks T T' := rfl

lemma tensor_length (T T' : Tasks) : (tensorTasks T T').length = T.length * T'.length := by
  induction T with
  | nil => simp [tensorTasks]
  | cons P T ih =>
    rw [tensor_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

lemma tensor_getElem? (T T' : Tasks) (i j : ℕ) (hi : i < T.length) (hj : j < T'.length) :
    (tensorTasks T T')[i * T'.length + j]? = some (T[i].tensor T'[j]) := by
  induction T generalizing i with
  | nil => simp at hi
  | cons P T ih =>
    rw [tensor_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by simpa using hj),
        List.getElem?_map, List.getElem?_eq_getElem hj]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [List.length_map, Nat.succ_mul]; omega),
        List.length_map, Nat.succ_mul, Nat.add_right_comm, Nat.add_sub_cancel]
      simpa using ih i (by simpa using hi)

def pairIdx (T T' : Tasks) (i : Fin T.length) (j : Fin T'.length) :
    Fin (tensorTasks T T').length :=
  ⟨i.1 * T'.length + j.1, by rw [tensor_length]; exact idx_lt i.2 j.2⟩

lemma len_pos (T T' : Tasks) (z : Fin (tensorTasks T T').length) : 0 < T'.length := by
  have h : z.1 < T.length * T'.length := lt_of_lt_of_eq z.2 (tensor_length T T')
  rcases Nat.eq_zero_or_pos T'.length with h0 | h0
  · rw [h0, Nat.mul_zero] at h; omega
  · exact h0

def divIdx (T T' : Tasks) (z : Fin (tensorTasks T T').length) : Fin T.length :=
  ⟨z.1 / T'.length, by
    have h : z.1 < T.length * T'.length := lt_of_lt_of_eq z.2 (tensor_length T T')
    exact (Nat.div_lt_iff_lt_mul (len_pos T T' z)).mpr h⟩

def modIdx (T T' : Tasks) (z : Fin (tensorTasks T T').length) : Fin T'.length :=
  ⟨z.1 % T'.length, Nat.mod_lt _ (len_pos T T' z)⟩

lemma divIdx_pair (T T' : Tasks) (i : Fin T.length) (j : Fin T'.length) :
    divIdx T T' (pairIdx T T' i j) = i := Fin.ext (div_pair j.2)

lemma modIdx_pair (T T' : Tasks) (i : Fin T.length) (j : Fin T'.length) :
    modIdx T T' (pairIdx T T' i j) = j := Fin.ext (mod_pair j.2)

lemma pair_div_mod (T T' : Tasks) (z : Fin (tensorTasks T T').length) :
    pairIdx T T' (divIdx T T' z) (modIdx T T' z) = z := Fin.ext (Nat.div_add_mod' _ _)

lemma pairIdx_inj (T T' : Tasks) (i i' : Fin T.length) (j j' : Fin T'.length) :
    pairIdx T T' i j = pairIdx T T' i' j' ↔ i = i' ∧ j = j' := by
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  exact pair_nat_eq j.2 j'.2

lemma get_pair (T T' : Tasks) (i : Fin T.length) (j : Fin T'.length) :
    (tensorTasks T T').get (pairIdx T T' i j) = (T.get i).tensor (T'.get j) := by
  have h1 : (tensorTasks T T')[(pairIdx T T' i j).1]? = some ((T.get i).tensor (T'.get j)) :=
    tensor_getElem? T T' i.1 j.1 i.2 j.2
  rw [List.getElem?_eq_getElem (pairIdx T T' i j).2] at h1
  simp only [List.get_eq_getElem]
  exact Option.some.inj h1

lemma get_z (T T' : Tasks) (z : Fin (tensorTasks T T').length) :
    (tensorTasks T T').get z = (T.get (divIdx T T' z)).tensor (T'.get (modIdx T T' z)) := by
  conv_lhs => rw [← pair_div_mod T T' z]
  exact get_pair _ _ _ _

/-! ## Index equivalences -/

abbrev Idx (R : Role) (T : Tasks) := Σ i : Fin T.length, {k // k ∈ R.K (T.get i)}

def ι (R : Role) (T T' : Tasks) (x : Idx R T × Idx R T') : Idx R (tensorTasks T T') :=
  ⟨pairIdx T T' x.1.1 x.2.1,
    ⟨keyPair (R.d1 (T'.get x.2.1)) (R.d2 (T'.get x.2.1)) x.1.2.val x.2.2.val, by
      rw [get_pair, R.hten]
      exact Finset.mem_image.mpr ⟨(x.1.2.val, x.2.2.val),
        Finset.mem_product.mpr ⟨x.1.2.prop, x.2.2.prop⟩, rfl⟩⟩⟩

lemma decomp (R : Role) (T T' : Tasks) (z : Idx R (tensorTasks T T')) :
    ∃ k ∈ R.K (T.get (divIdx T T' z.1)), ∃ k' ∈ R.K (T'.get (modIdx T T' z.1)),
      z.2.val = keyPair (R.d1 (T'.get (modIdx T T' z.1))) (R.d2 (T'.get (modIdx T T' z.1))) k k' := by
  have h : z.2.val ∈ R.K ((T.get (divIdx T T' z.1)).tensor (T'.get (modIdx T T' z.1))) := by
    rw [← get_z]; exact z.2.prop
  rw [R.hten] at h
  obtain ⟨⟨k, k'⟩, hkk, he⟩ := Finset.mem_image.mp h
  exact ⟨k, (Finset.mem_product.mp hkk).1, k', (Finset.mem_product.mp hkk).2, he.symm⟩

def πL (R : Role) (T T' : Tasks) (z : Idx R (tensorTasks T T')) : Idx R T :=
  ⟨divIdx T T' z.1, ⟨keyFst (T.get (divIdx T T' z.1)).shape.numVars
      (R.d1 (T'.get (modIdx T T' z.1))) (R.d2 (T'.get (modIdx T T' z.1))) z.2.val, by
    obtain ⟨k, hk, k', hk', he⟩ := decomp R T T' z
    obtain ⟨hl, -, -⟩ := R.hmem _ k hk
    obtain ⟨-, h1, h2⟩ := R.hmem _ k' hk'
    rw [he, keyFst_pair hl h1 h2]; exact hk⟩⟩

def πR (R : Role) (T T' : Tasks) (z : Idx R (tensorTasks T T')) : Idx R T' :=
  ⟨modIdx T T' z.1, ⟨keySnd (T.get (divIdx T T' z.1)).shape.numVars
      (R.d1 (T'.get (modIdx T T' z.1))) (R.d2 (T'.get (modIdx T T' z.1))) z.2.val, by
    obtain ⟨k, hk, k', hk', he⟩ := decomp R T T' z
    obtain ⟨hl, -, -⟩ := R.hmem _ k hk
    obtain ⟨-, h1, h2⟩ := R.hmem _ k' hk'
    rw [he, keySnd_pair hl h1 h2]; exact hk'⟩⟩

def eqv (R : Role) (T T' : Tasks) : Idx R T × Idx R T' ≃ Idx R (tensorTasks T T') where
  toFun := ι R T T'
  invFun z := (πL R T T' z, πR R T T' z)
  left_inv x := by
    obtain ⟨⟨i, k⟩, ⟨j, k'⟩⟩ := x
    have hd : divIdx T T' (pairIdx T T' i j) = i := divIdx_pair _ _ _ _
    have hm : modIdx T T' (pairIdx T T' i j) = j := modIdx_pair _ _ _ _
    obtain ⟨hl, -, -⟩ := R.hmem _ _ k.2
    obtain ⟨-, h1, h2⟩ := R.hmem _ _ k'.2
    refine Prod.ext (Sigma.subtype_ext hd ?_) (Sigma.subtype_ext hm ?_)
    · show keyFst (T.get (divIdx T T' (pairIdx T T' i j))).shape.numVars
        (R.d1 (T'.get (modIdx T T' (pairIdx T T' i j))))
        (R.d2 (T'.get (modIdx T T' (pairIdx T T' i j))))
        (keyPair (R.d1 (T'.get j)) (R.d2 (T'.get j)) k.val k'.val) = k.val
      rw [hd, hm]; exact keyFst_pair hl h1 h2
    · show keySnd (T.get (divIdx T T' (pairIdx T T' i j))).shape.numVars
        (R.d1 (T'.get (modIdx T T' (pairIdx T T' i j))))
        (R.d2 (T'.get (modIdx T T' (pairIdx T T' i j))))
        (keyPair (R.d1 (T'.get j)) (R.d2 (T'.get j)) k.val k'.val) = k'.val
      rw [hd, hm]; exact keySnd_pair hl h1 h2
  right_inv z := by
    refine Sigma.subtype_ext (pair_div_mod T T' z.1) ?_
    exact pair_fst_snd _ _ _ _

lemma eqv_fst (R : Role) (T T' : Tasks) (x : Idx R T × Idx R T') :
    (eqv R T T' x).1 = pairIdx T T' x.1.1 x.2.1 := rfl

lemma eqv_snd (R : Role) (T T' : Tasks) (x : Idx R T × Idx R T') :
    (eqv R T T' x).2.val = keyPair (R.d1 (T'.get x.2.1)) (R.d2 (T'.get x.2.1)) x.1.2.val x.2.2.val :=
  rfl


/-! ## Factorisation of the target coefficients -/

lemma lc_pair {o a b o' a' b' : Key} {p q r : ℕ}
    (hab : a.1.length = b.1.length) (hoa : o.1.length = a.1.length)
    (ho1 : o'.2.1 < p) (ha1 : a'.2.1 < p) (ha2 : a'.2.2 < q) (hb1 : b'.2.1 < q)
    (ho2 : o'.2.2 < r) (hb2 : b'.2.2 < r) :
    localCoefficient (keyPair p r o o') (keyPair p q a a') (keyPair q r b b') =
      localCoefficient o a b * localCoefficient o' a' b' := by
  obtain ⟨lo, io, jo⟩ := o; obtain ⟨la, ia, ja⟩ := a; obtain ⟨lb, ib, jb⟩ := b
  obtain ⟨lo', io', jo'⟩ := o'; obtain ⟨la', ia', ja'⟩ := a'; obtain ⟨lb', ib', jb'⟩ := b'
  simp only at hab hoa ho1 ha1 ha2 hb1 ho2 hb2
  unfold localCoefficient keyPair
  simp only
  rw [List.zipWith_append hab]
  have hlist : lo ++ lo' = List.zipWith (· + ·) la lb ++ List.zipWith (· + ·) la' lb' ↔
      lo = List.zipWith (· + ·) la lb ∧ lo' = List.zipWith (· + ·) la' lb' := by
    constructor
    · intro h; exact List.append_inj h (by simp [hoa, hab])
    · rintro ⟨rfl, rfl⟩; rfl
  rw [ite_zero_mul_ite_zero, one_mul]
  refine if_congr ?_ rfl rfl
  rw [hlist, pair_nat_eq ho1 ha1, pair_nat_eq ha2 hb1, pair_nat_eq ho2 hb2]
  tauto

lemma tc_tensor (T T' : Tasks) (c : OutputIndex T × OutputIndex T')
    (x : LeftIndex T × LeftIndex T') (y : RightIndex T × RightIndex T') :
    targetCoefficient (tensorTasks T T') (eqv outR T T' c) (eqv leftR T T' x)
        (eqv rightR T T' y) =
      targetCoefficient T c.1 x.1 y.1 * targetCoefficient T' c.2 x.2 y.2 := by
  obtain ⟨⟨i, ko⟩, ⟨j, ko'⟩⟩ := c
  obtain ⟨⟨ia, ka⟩, ⟨ja, ka'⟩⟩ := x
  obtain ⟨⟨ib, kb⟩, ⟨jb, kb'⟩⟩ := y
  unfold targetCoefficient
  simp only [eqv_fst, eqv_snd, pairIdx_inj]
  by_cases h1 : i = ia ∧ i = ib
  · by_cases h2 : j = ja ∧ j = jb
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      rw [if_pos (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ : (i = i ∧ j = j) ∧ (i = i ∧ j = j)),
        if_pos (⟨rfl, rfl⟩ : i = i ∧ i = i), if_pos (⟨rfl, rfl⟩ : j = j ∧ j = j)]
      obtain ⟨hlo, -, -⟩ := mem_cK ko.2
      obtain ⟨hla, -, -⟩ := mem_cK ka.2
      obtain ⟨hlb, -, -⟩ := mem_cK kb.2
      obtain ⟨-, ho1, ho2⟩ := mem_cK ko'.2
      obtain ⟨-, ha1, ha2⟩ := mem_cK ka'.2
      obtain ⟨-, hb1, hb2⟩ := mem_cK kb'.2
      exact lc_pair (hla.trans hlb.symm) (hlo.trans hla.symm) ho1 ha1 ha2 hb1 ho2 hb2
    · have h : ¬((i = ia ∧ j = ja) ∧ (i = ib ∧ j = jb)) := fun h => h2 ⟨h.1.2, h.2.2⟩
      rw [if_neg h, if_neg h2, mul_zero]
  · have h : ¬((i = ia ∧ j = ja) ∧ (i = ib ∧ j = jb)) := fun h => h1 ⟨h.1.1, h.2.1⟩
    rw [if_neg h, if_neg h1, zero_mul]


/-! ## Laurent polynomial helpers -/

lemma rl_mul (a b : ℚ) : rationalLaurent a * rationalLaurent b = rationalLaurent (a * b) := by
  unfold rationalLaurent
  rw [AddMonoidAlgebra.single_mul_single, add_zero]

lemma rl_coeff_ne (a : ℚ) {k : ℤ} (hk : k ≠ 0) : (rationalLaurent a).coeff k = 0 := by
  simp [rationalLaurent, hk]

lemma rl_rational (a : ℚ) : IsRationalLaurent (rationalLaurent a) := fun _ hk => rl_coeff_ne a hk

lemma rl_of_rational {x : Laurent} (hx : IsRationalLaurent x) :
    rationalLaurent (x.coeff 0) = x := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp [rationalLaurent]
  · rw [hx k hk]; simp [rationalLaurent, hk]

lemma rational_mul {x y : Laurent} (hx : IsRationalLaurent x) (hy : IsRationalLaurent y) :
    IsRationalLaurent (x * y) := by
  rw [← rl_of_rational hx, ← rl_of_rational hy, rl_mul]
  exact rl_rational _

lemma coeff_mul_eq_zero (x y : Laurent) (k : ℤ)
    (h : ∀ i j, x.coeff i ≠ 0 → y.coeff j ≠ 0 → i + j ≠ k) : (x * y).coeff k = 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  dsimp only
  rw [if_neg (h i j (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj))]

def NonNeg (x : Laurent) : Prop := ∀ k : ℤ, k < 0 → x.coeff k = 0

lemma pe_mul {x y : Laurent} (hx : NonNeg x) (hy : PositiveError y) : PositiveError (x * y) := by
  intro k hk
  apply coeff_mul_eq_zero
  intro i j hi hj hij
  have h1 : 0 ≤ i := by
    by_contra h; exact hi (hx i (by omega))
  have h2 : 0 < j := by
    by_contra h; exact hj (hy j (by omega))
  omega

lemma pe_add {x y : Laurent} (hx : PositiveError x) (hy : PositiveError y) :
    PositiveError (x + y) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx k hk, hy k hk, add_zero]

lemma nonneg_of_pe {x : Laurent} (t : ℚ) (hx : PositiveError (x - rationalLaurent t)) :
    NonNeg x := by
  intro k hk
  have := hx k (by omega)
  rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, rl_coeff_ne t (by omega), sub_zero] at this

lemma nonneg_rl (t : ℚ) : NonNeg (rationalLaurent t) := fun _ hk => rl_coeff_ne t (by omega)

lemma pe_prod {x y : Laurent} {t t' : ℚ} (hx : PositiveError (x - rationalLaurent t))
    (hy : PositiveError (y - rationalLaurent t')) :
    PositiveError (x * y - rationalLaurent (t * t')) := by
  have e : x * y - rationalLaurent (t * t') =
      x * (y - rationalLaurent t') + rationalLaurent t' * (x - rationalLaurent t) := by
    rw [← rl_mul]; ring
  rw [e]
  exact pe_add (pe_mul (nonneg_of_pe t hx) hy) (pe_mul (nonneg_rl t') hx)

lemma deg_mul {x y : Laurent} {d d' : ℕ} (hx : ∀ k : ℤ, (d : ℤ) < k → x.coeff k = 0)
    (hy : ∀ k : ℤ, (d' : ℤ) < k → y.coeff k = 0) :
    ∀ k : ℤ, ((d + d' : ℕ) : ℤ) < k → (x * y).coeff k = 0 := by
  intro k hk
  apply coeff_mul_eq_zero
  intro i j hi hj hij
  have h1 : i ≤ d := by
    by_contra h; exact hi (hx i (by omega))
  have h2 : j ≤ d' := by
    by_contra h; exact hj (hy j (by omega))
  push_cast at hk
  omega

/-! ## Sums -/

lemma reindex3 {A A₀ B B₀ C C₀ M : Type*} [Fintype A] [Fintype A₀] [Fintype B] [Fintype B₀]
    [Fintype C] [Fintype C₀] [AddCommMonoid M]
    (e1 : A ≃ A₀) (e2 : B ≃ B₀) (e3 : C ≃ C₀) (F : A₀ → B₀ → C₀ → M) :
    ∑ c, ∑ x, ∑ y, F c x y = ∑ c, ∑ x, ∑ y, F (e1 c) (e2 x) (e3 y) := by
  rw [← e1.sum_comp]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← e2.sum_comp]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← e3.sum_comp]

lemma reindex2 {A A₀ B B₀ M : Type*} [Fintype A] [Fintype A₀] [Fintype B] [Fintype B₀]
    [AddCommMonoid M] (e1 : A ≃ A₀) (e2 : B ≃ B₀) (F : A₀ → B₀ → M) :
    ∑ c, ∑ x, F c x = ∑ c, ∑ x, F (e1 c) (e2 x) := by
  rw [← e1.sum_comp]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← e2.sum_comp]

lemma sum3_prod {A A' B B' C C' R : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    [Fintype C] [Fintype C'] [CommSemiring R]
    (f : A → B → C → R) (g : A' → B' → C' → R) :
    ∑ c : A × A', ∑ x : B × B', ∑ y : C × C', f c.1 x.1 y.1 * g c.2 x.2 y.2 =
      (∑ c, ∑ x, ∑ y, f c x y) * (∑ c, ∑ x, ∑ y, g c x y) := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma sum2_prod {A A' B B' R : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    [CommSemiring R] (f : A → B → R) (g : A' → B' → R) :
    ∑ c : A × A', ∑ x : B × B', f c.1 x.1 * g c.2 x.2 =
      (∑ c, ∑ x, f c x) * (∑ c, ∑ x, g c x) := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ## Tensor product of packings -/

noncomputable def tensorData {T S T' S' : Tasks} (D : PackingData T S) (E : PackingData T' S') :
    PackingData (tensorTasks T T') (tensorTasks S S') where
  left x a := D.left ((eqv leftR S S').symm x).1 ((eqv leftR T T').symm a).1 *
    E.left ((eqv leftR S S').symm x).2 ((eqv leftR T T').symm a).2
  right y b := D.right ((eqv rightR S S').symm y).1 ((eqv rightR T T').symm b).1 *
    E.right ((eqv rightR S S').symm y).2 ((eqv rightR T T').symm b).2
  decode o c := D.decode ((eqv outR T T').symm o).1 ((eqv outR S S').symm c).1 *
    E.decode ((eqv outR T T').symm o).2 ((eqv outR S S').symm c).2

lemma tensorData_coef {T S T' S' : Tasks} (D : PackingData T S) (E : PackingData T' S')
    (o : OutputIndex T × OutputIndex T') (a : LeftIndex T × LeftIndex T')
    (b : RightIndex T × RightIndex T') :
    (tensorData D E).coefficient (eqv outR T T' o) (eqv leftR T T' a) (eqv rightR T T' b) =
      D.coefficient o.1 a.1 b.1 * E.coefficient o.2 a.2 b.2 := by
  unfold PackingData.coefficient
  rw [reindex3 (eqv outR S S') (eqv leftR S S') (eqv rightR S S'), ← sum3_prod]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun x _ =>
    Finset.sum_congr rfl (fun y _ => ?_)))
  simp only [tensorData, Equiv.symm_apply_apply, tc_tensor, ← rl_mul]
  ring

theorem part1 (mode : Mode) (T S T' S' : Tasks) (D : PackingData T S) (E : PackingData T' S')
    (hD : D.Valid mode) (hE : E.Valid mode) :
    ∃ C : PackingData (tensorTasks T T') (tensorTasks S S'), C.Valid mode ∧
      (tensorTasks T T').length = T.length * T'.length ∧
      (tensorTasks S S').length = S.length * S'.length ∧
      ∀ d d' : ℕ, D.DegreeAtMost d → E.DegreeAtMost d' → C.DegreeAtMost (d + d') := by
  refine ⟨tensorData D E, ?_, tensor_length _ _, tensor_length _ _, ?_⟩
  · cases mode with
    | exact =>
      obtain ⟨hl, hr, hd, hc⟩ := hD
      obtain ⟨hl', hr', hd', hc'⟩ := hE
      refine ⟨fun x a => rational_mul (hl _ _) (hl' _ _), fun y b => rational_mul (hr _ _) (hr' _ _),
        fun o c => rational_mul (hd _ _) (hd' _ _), ?_⟩
      intro zo za zb
      obtain ⟨o, rfl⟩ := (eqv outR T T').surjective zo
      obtain ⟨a, rfl⟩ := (eqv leftR T T').surjective za
      obtain ⟨b, rfl⟩ := (eqv rightR T T').surjective zb
      rw [tensorData_coef, hc, hc', rl_mul, tc_tensor]
    | approximate =>
      intro zo za zb
      obtain ⟨o, rfl⟩ := (eqv outR T T').surjective zo
      obtain ⟨a, rfl⟩ := (eqv leftR T T').surjective za
      obtain ⟨b, rfl⟩ := (eqv rightR T T').surjective zb
      rw [tensorData_coef, tc_tensor]
      exact pe_prod (hD _ _ _) (hE _ _ _)
  · intro d d' hd hd' zo za zb k hk
    obtain ⟨o, rfl⟩ := (eqv outR T T').surjective zo
    obtain ⟨a, rfl⟩ := (eqv leftR T T').surjective za
    obtain ⟨b, rfl⟩ := (eqv rightR T T').surjective zb
    rw [tensorData_coef]
    exact deg_mul (hd _ _ _) (hd' _ _ _) k hk


/-! ## Same-left packings -/

lemma slt_closed (U : Tasks) (o : OutputIndex U) (κ : Key) (b : RightIndex U) :
    sameLeftTarget U o κ b = if o.1 = b.1 ∧ κ ∈ (U.get o.1).leftKeys then
      localCoefficient o.2.val κ b.2.val else 0 := by
  classical
  unfold sameLeftTarget targetCoefficient
  rw [Fintype.sum_sigma, Finset.sum_eq_single o.1]
  · rw [Finset.sum_coe_sort (U.get o.1).leftKeys (fun k => if k = κ then
      (if o.1 = o.1 ∧ o.1 = b.1 then localCoefficient o.2.val k b.2.val else 0) else 0)]
    rw [Finset.sum_ite_eq']
    by_cases h1 : κ ∈ (U.get o.1).leftKeys <;> by_cases h2 : o.1 = b.1 <;> simp only [h1, h2] <;>
      simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k _
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma lk_tensor (P Q : SelectedProduct) :
    (P.tensor Q).leftKeys =
      (P.leftKeys ×ˢ Q.leftKeys).image (fun kk => keyPair Q.p Q.q kk.1 kk.2) :=
  leftR.hten P Q

lemma slt_tensor (U U' : Tasks) (m p' q' : ℕ)
    (hU : ∀ i : Fin U.length, (U.get i).leftKeys.Nonempty → (U.get i).shape.numVars = m)
    (hU' : ∀ j : Fin U'.length, (U'.get j).leftKeys.Nonempty →
      (U'.get j).p = p' ∧ (U'.get j).q = q')
    (c : OutputIndex U × OutputIndex U') (κ : Key) (y : RightIndex U × RightIndex U') :
    sameLeftTarget (tensorTasks U U') (eqv outR U U' c) κ (eqv rightR U U' y) =
      sameLeftTarget U c.1 (keyFst m p' q' κ) y.1 *
        sameLeftTarget U' c.2 (keySnd m p' q' κ) y.2 := by
  obtain ⟨⟨i, ko⟩, ⟨j, ko'⟩⟩ := c
  obtain ⟨⟨ib, kb⟩, ⟨jb, kb'⟩⟩ := y
  rw [slt_closed, slt_closed, slt_closed]
  simp only [eqv_fst, eqv_snd, pairIdx_inj, get_pair]
  by_cases hidx : i = ib ∧ j = jb
  · obtain ⟨rfl, rfl⟩ := hidx
    simp only [and_self, true_and]
    by_cases hκ : κ ∈ ((U.get i).tensor (U'.get j)).leftKeys
    · rw [if_pos hκ]
      have hκ' := hκ
      rw [lk_tensor] at hκ'
      obtain ⟨⟨k, k'⟩, hkk, he⟩ := Finset.mem_image.mp hκ'
      obtain ⟨hk, hk'⟩ := Finset.mem_product.mp hkk
      simp only at he hk hk'
      have hm := hU i ⟨k, hk⟩
      obtain ⟨hp, hq⟩ := hU' j ⟨k', hk'⟩
      subst hm hp hq he
      obtain ⟨hl, -, -⟩ := mem_cK hk
      obtain ⟨-, h1, h2⟩ := mem_cK hk'
      rw [keyFst_pair hl h1 h2, keySnd_pair hl h1 h2, if_pos hk, if_pos hk']
      obtain ⟨hlo, -, -⟩ := mem_cK ko.2
      obtain ⟨hlb, -, -⟩ := mem_cK kb.2
      obtain ⟨-, ho1, ho2⟩ := mem_cK ko'.2
      obtain ⟨-, hb1, hb2⟩ := mem_cK kb'.2
      exact lc_pair (hl.trans hlb.symm) (hlo.trans hl.symm) ho1 h1 h2 hb1 ho2 hb2
    · rw [if_neg hκ]
      by_cases h1 : keyFst m p' q' κ ∈ (U.get i).leftKeys
      · by_cases h2 : keySnd m p' q' κ ∈ (U'.get j).leftKeys
        · exfalso; apply hκ
          obtain ⟨hp, hq⟩ := hU' j ⟨_, h2⟩
          rw [lk_tensor]
          refine Finset.mem_image.mpr ⟨(keyFst m p' q' κ, keySnd m p' q' κ),
            Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
          simp only [hp, hq]
          exact pair_fst_snd _ _ _ _
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · have h0 : ¬((i = ib ∧ j = jb) ∧ κ ∈ ((U.get i).tensor (U'.get j)).leftKeys) :=
      fun h => hidx h.1
    rw [if_neg h0]
    by_cases hi : i = ib
    · have hj : ¬(j = jb ∧ keySnd m p' q' κ ∈ (U'.get j).leftKeys) :=
        fun h => hidx ⟨hi, h.1⟩
      rw [if_neg hj, mul_zero]
    · have hi' : ¬(i = ib ∧ keyFst m p' q' κ ∈ (U.get i).leftKeys) := fun h => hi h.1
      rw [if_neg hi', zero_mul]

lemma lk_dims {P P' : SelectedProduct} (h : P.leftKeys = P'.leftKeys)
    (hne : P.leftKeys.Nonempty) :
    P.shape.numVars = P'.shape.numVars ∧ P.p = P'.p ∧ P.q = P'.q := by
  have hpos : ∀ X : SelectedProduct, 0 < X.p ∧ 0 < X.q :=
    fun X => ⟨(X.edge 1).pos, (X.edge 2).pos⟩
  obtain ⟨k, hk⟩ := hne
  have hk' : k ∈ P'.leftKeys := h ▸ hk
  obtain ⟨⟨u, hu, hul⟩, -, -⟩ := mem_cK_iff.mp hk
  obtain ⟨⟨u', hu', hul'⟩, -, -⟩ := mem_cK_iff.mp hk'
  have h1 : (k.1, P.p - 1, P.q - 1) ∈ P'.leftKeys := by
    rw [← h]
    exact mem_cK_iff.mpr ⟨⟨u, hu, hul⟩, by have := (hpos P).1; simp only; omega,
      by have := (hpos P).2; simp only; omega⟩
  have h2 : (k.1, P'.p - 1, P'.q - 1) ∈ P.leftKeys := by
    rw [h]
    exact mem_cK_iff.mpr ⟨⟨u', hu', hul'⟩, by have := (hpos P').1; simp only; omega,
      by have := (hpos P').2; simp only; omega⟩
  obtain ⟨-, a1, a2⟩ := mem_cK h1
  obtain ⟨-, b1, b2⟩ := mem_cK h2
  simp only at a1 a2 b1 b2
  have hp := (hpos P).1; have hp' := (hpos P').1; have hq := (hpos P).2; have hq' := (hpos P').2
  refine ⟨?_, by omega, by omega⟩
  have e := congrArg List.length (hul.trans hul'.symm)
  simpa only [List.length_ofFn] using e

lemma uniform (L : Tasks) (h : ∀ P ∈ L, ∀ Q ∈ L, P.leftKeys = Q.leftKeys) :
    ∃ m p q : ℕ, ∀ P ∈ L, P.leftKeys.Nonempty → P.shape.numVars = m ∧ P.p = p ∧ P.q = q := by
  by_cases hex : ∃ P ∈ L, P.leftKeys.Nonempty
  · obtain ⟨P₀, hP₀, -⟩ := hex
    exact ⟨P₀.shape.numVars, P₀.p, P₀.q, fun P hP hne => lk_dims (h P hP P₀ hP₀) hne⟩
  · exact ⟨0, 0, 0, fun P hP hne => absurd ⟨P, hP, hne⟩ hex⟩

lemma mem_tensor {T T' : Tasks} {X : SelectedProduct} (h : X ∈ tensorTasks T T') :
    ∃ P ∈ T, ∃ Q ∈ T', X = P.tensor Q := by
  unfold tensorTasks at h
  rw [List.mem_flatMap] at h
  obtain ⟨P, hP, hX⟩ := h
  rw [List.mem_map] at hX
  obtain ⟨Q, hQ, rfl⟩ := hX
  exact ⟨P, hP, Q, hQ, rfl⟩

lemma mem_tensor_app {T S T' S' : Tasks} {X : SelectedProduct}
    (h : X ∈ tensorTasks T T' ++ tensorTasks S S') :
    ∃ P ∈ T ++ S, ∃ Q ∈ T' ++ S', X = P.tensor Q := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_tensor h
    exact ⟨P, List.mem_append_left _ hP, Q, List.mem_append_left _ hQ, rfl⟩
  · obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_tensor h
    exact ⟨P, List.mem_append_right _ hP, Q, List.mem_append_right _ hQ, rfl⟩

lemma sls_tensor (T S T' S' : Tasks) (h : SameLeftSpaces T S) (h' : SameLeftSpaces T' S') :
    SameLeftSpaces (tensorTasks T T') (tensorTasks S S') := by
  intro X hX Y hY
  obtain ⟨P1, hP1, Q1, hQ1, rfl⟩ := mem_tensor_app hX
  obtain ⟨P2, hP2, Q2, hQ2, rfl⟩ := mem_tensor_app hY
  have hQ := h' Q1 hQ1 Q2 hQ2
  rw [lk_tensor, lk_tensor, h P1 hP1 P2 hP2]
  by_cases hne : Q1.leftKeys.Nonempty
  · obtain ⟨-, hp, hq⟩ := lk_dims hQ hne
    rw [hQ, hp, hq]
  · rw [← hQ, Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

noncomputable def tensorSL {T S T' S' : Tasks} (D : SLPackingData T S)
    (E : SLPackingData T' S') : SLPackingData (tensorTasks T T') (tensorTasks S S') where
  right y b := D.right ((eqv rightR S S').symm y).1 ((eqv rightR T T').symm b).1 *
    E.right ((eqv rightR S S').symm y).2 ((eqv rightR T T').symm b).2
  decode o c := D.decode ((eqv outR T T').symm o).1 ((eqv outR S S').symm c).1 *
    E.decode ((eqv outR T T').symm o).2 ((eqv outR S S').symm c).2

lemma tensorSL_coef {T S T' S' : Tasks} (D : SLPackingData T S) (E : SLPackingData T' S')
    (m p' q' : ℕ)
    (hS : ∀ i : Fin S.length, (S.get i).leftKeys.Nonempty → (S.get i).shape.numVars = m)
    (hS' : ∀ j : Fin S'.length, (S'.get j).leftKeys.Nonempty →
      (S'.get j).p = p' ∧ (S'.get j).q = q')
    (o : OutputIndex T × OutputIndex T') (κ : Key) (b : RightIndex T × RightIndex T') :
    (tensorSL D E).coefficient (eqv outR T T' o) κ (eqv rightR T T' b) =
      D.coefficient o.1 (keyFst m p' q' κ) b.1 * E.coefficient o.2 (keySnd m p' q' κ) b.2 := by
  unfold SLPackingData.coefficient
  rw [reindex2 (eqv outR S S') (eqv rightR S S'), ← sum2_prod]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun y _ => ?_))
  simp only [tensorSL, Equiv.symm_apply_apply, slt_tensor S S' m p' q' hS hS', ← rl_mul]
  ring

theorem part2 (mode : Mode) (T S T' S' : Tasks) (D : SLPackingData T S)
    (E : SLPackingData T' S') (hD : D.Valid mode) (hE : E.Valid mode) :
    ∃ C : SLPackingData (tensorTasks T T') (tensorTasks S S'), C.Valid mode ∧
      (tensorTasks T T').length = T.length * T'.length ∧
      (tensorTasks S S').length = S.length * S'.length ∧
      ∀ d d' : ℕ, D.DegreeAtMost d → E.DegreeAtMost d' → C.DegreeAtMost (d + d') := by
  obtain ⟨hsame, hD⟩ := hD
  obtain ⟨hsame', hE⟩ := hE
  obtain ⟨m, _p, _q, hu⟩ := uniform (T ++ S) hsame
  obtain ⟨_m', p', q', hu'⟩ := uniform (T' ++ S') hsame'
  have hT : ∀ i : Fin T.length, (T.get i).leftKeys.Nonempty → (T.get i).shape.numVars = m :=
    fun i hne => (hu _ (List.mem_append_left _ (List.get_mem _ _)) hne).1
  have hS : ∀ i : Fin S.length, (S.get i).leftKeys.Nonempty → (S.get i).shape.numVars = m :=
    fun i hne => (hu _ (List.mem_append_right _ (List.get_mem _ _)) hne).1
  have hT' : ∀ j : Fin T'.length, (T'.get j).leftKeys.Nonempty →
      (T'.get j).p = p' ∧ (T'.get j).q = q' :=
    fun j hne => (hu' _ (List.mem_append_left _ (List.get_mem _ _)) hne).2
  have hS' : ∀ j : Fin S'.length, (S'.get j).leftKeys.Nonempty →
      (S'.get j).p = p' ∧ (S'.get j).q = q' :=
    fun j hne => (hu' _ (List.mem_append_right _ (List.get_mem _ _)) hne).2
  refine ⟨tensorSL D E, ⟨sls_tensor T S T' S' hsame hsame', ?_⟩, tensor_length _ _,
    tensor_length _ _, ?_⟩
  · cases mode with
    | exact =>
      obtain ⟨hr, hd, hc⟩ := hD
      obtain ⟨hr', hd', hc'⟩ := hE
      refine ⟨fun y b => rational_mul (hr _ _) (hr' _ _),
        fun o c => rational_mul (hd _ _) (hd' _ _), ?_⟩
      intro zo κ zb
      obtain ⟨o, rfl⟩ := (eqv outR T T').surjective zo
      obtain ⟨b, rfl⟩ := (eqv rightR T T').surjective zb
      rw [tensorSL_coef D E m p' q' hS hS', hc, hc', rl_mul, slt_tensor T T' m p' q' hT hT']
    | approximate =>
      intro zo κ zb
      obtain ⟨o, rfl⟩ := (eqv outR T T').surjective zo
      obtain ⟨b, rfl⟩ := (eqv rightR T T').surjective zb
      rw [tensorSL_coef D E m p' q' hS hS', slt_tensor T T' m p' q' hT hT']
      exact pe_prod (hD _ _ _) (hE _ _ _)
  · intro d d' hd hd' zo κ zb k hk
    obtain ⟨o, rfl⟩ := (eqv outR T T').surjective zo
    obtain ⟨b, rfl⟩ := (eqv rightR T T').surjective zb
    rw [tensorSL_coef D E m p' q' hS hS']
    exact deg_mul (hd _ _ _) (hd' _ _ _) k hk


/-! ## Effort and compression -/

lemma tensorSupport_nonempty {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n)) :
    (tensorSupport I J).Nonempty ↔ I.Nonempty ∧ J.Nonempty := by
  unfold tensorSupport
  rw [Finset.image_nonempty, Finset.nonempty_product]

lemma image_castAdd {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n))
    (hJ : J.Nonempty) (k : Fin m) :
    (tensorSupport I J).image (fun e => e (Fin.castAdd n k)) = I.image (fun e => e k) := by
  ext x
  simp only [tensorSupport, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨e, ⟨u, v, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨u, hu, by simp [appendExponent]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := hJ
    exact ⟨appendExponent u v, ⟨u, v, ⟨hu, hv⟩, rfl⟩, by simp [appendExponent]⟩

lemma image_natAdd {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n))
    (hI : I.Nonempty) (k : Fin n) :
    (tensorSupport I J).image (fun e => e (Fin.natAdd m k)) = J.image (fun e => e k) := by
  ext x
  simp only [tensorSupport, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨e, ⟨u, v, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨v, hv, by simp [appendExponent]⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu⟩ := hI
    exact ⟨appendExponent u v, ⟨u, v, ⟨hu, hv⟩, rfl⟩, by simp [appendExponent]⟩

lemma rangeLength_congr {m m' : ℕ} (I : Finset (Exponent m)) (I' : Finset (Exponent m'))
    (k : Fin m) (k' : Fin m') (hne : I.Nonempty ↔ I'.Nonempty)
    (h : I.image (fun e => e k) = I'.image (fun e => e k')) :
    rangeLength I k = rangeLength I' k' := by
  unfold rangeLength
  by_cases hI : I.Nonempty
  · rw [dif_pos hI, dif_pos (hne.mp hI)]
    simp only [h]
  · rw [dif_neg hI, dif_neg (fun h' => hI (hne.mpr h'))]

lemma rl_castAdd {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n))
    (_hI : I.Nonempty) (hJ : J.Nonempty) (k : Fin m) :
    rangeLength (tensorSupport I J) (Fin.castAdd n k) = rangeLength I k :=
  rangeLength_congr _ _ _ _ (by rw [tensorSupport_nonempty]; tauto) (image_castAdd I J hJ k)

lemma rl_natAdd {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n))
    (hI : I.Nonempty) (_hJ : J.Nonempty) (k : Fin n) :
    rangeLength (tensorSupport I J) (Fin.natAdd m k) = rangeLength J k :=
  rangeLength_congr _ _ _ _ (by rw [tensorSupport_nonempty]; tauto) (image_natAdd I J hI k)

lemma shape_effort_tensor (P Q : Shape) : (P.tensor Q).effort = P.effort * Q.effort := by
  unfold Shape.effort
  by_cases hP : P.left.Nonempty ∧ P.right.Nonempty ∧ P.output.Nonempty
  · by_cases hQ : Q.left.Nonempty ∧ Q.right.Nonempty ∧ Q.output.Nonempty
    · have hPQ : (P.tensor Q).left.Nonempty ∧ (P.tensor Q).right.Nonempty ∧
          (P.tensor Q).output.Nonempty :=
        ⟨(tensorSupport_nonempty _ _).mpr ⟨hP.1, hQ.1⟩,
          (tensorSupport_nonempty _ _).mpr ⟨hP.2.1, hQ.2.1⟩,
          (tensorSupport_nonempty _ _).mpr ⟨hP.2.2, hQ.2.2⟩⟩
      rw [if_pos hPQ, if_pos hP, if_pos hQ]
      refine (Fin.prod_univ_add (a := P.numVars) (b := Q.numVars) _).trans ?_
      dsimp only [Shape.tensor]
      simp only [rl_castAdd _ _ hP.1 hQ.1, rl_castAdd _ _ hP.2.1 hQ.2.1,
        rl_castAdd _ _ hP.2.2 hQ.2.2, rl_natAdd _ _ hP.1 hQ.1, rl_natAdd _ _ hP.2.1 hQ.2.1,
        rl_natAdd _ _ hP.2.2 hQ.2.2]
    · have hPQ : ¬((P.tensor Q).left.Nonempty ∧ (P.tensor Q).right.Nonempty ∧
          (P.tensor Q).output.Nonempty) := by
        intro h
        exact hQ ⟨((tensorSupport_nonempty _ _).mp h.1).2,
          ((tensorSupport_nonempty _ _).mp h.2.1).2, ((tensorSupport_nonempty _ _).mp h.2.2).2⟩
      rw [if_neg hPQ, if_neg hQ, mul_zero]
  · have hPQ : ¬((P.tensor Q).left.Nonempty ∧ (P.tensor Q).right.Nonempty ∧
        (P.tensor Q).output.Nonempty) := by
      intro h
      exact hP ⟨((tensorSupport_nonempty _ _).mp h.1).1,
        ((tensorSupport_nonempty _ _).mp h.2.1).1, ((tensorSupport_nonempty _ _).mp h.2.2).1⟩
    rw [if_neg hPQ, if_neg hP, zero_mul]

lemma effort_tensor (P Q : SelectedProduct) : (P.tensor Q).effort = P.effort * Q.effort := by
  unfold SelectedProduct.effort
  rw [p_tensor, q_tensor, r_tensor]
  show P.p * Q.p * (P.q * Q.q) * (P.r * Q.r) * (P.shape.tensor Q.shape).effort = _
  rw [shape_effort_tensor]
  ring

lemma totalEffort_tensor (T T' : Tasks) :
    totalEffort (tensorTasks T T') = totalEffort T * totalEffort T' := by
  induction T with
  | nil => simp [tensorTasks, totalEffort]
  | cons P T ih =>
    rw [tensor_cons]
    unfold totalEffort at ih ⊢
    rw [List.map_append, List.sum_append, ih, List.map_map]
    simp only [Function.comp_def, effort_tensor, List.sum_map_mul_left, List.map_cons,
      List.sum_cons]
    ring

theorem part4 (T S T' S' : Tasks) :
    compression (tensorTasks T T') (tensorTasks S S') = compression T S * compression T' S' := by
  unfold compression
  rw [totalEffort_tensor, totalEffort_tensor]
  push_cast
  exact mul_div_mul_comm _ _ _ _

end P2M_e1415074

open P2M_e1415074

theorem solution :
  (∀ (mode : Mode) (T S T' S' : Tasks)
    (D : PackingData T S) (E : PackingData T' S'), D.Valid mode → E.Valid mode →
    ∃ C : PackingData (tensorTasks T T') (tensorTasks S S'), C.Valid mode ∧
      (tensorTasks T T').length = T.length * T'.length ∧
      (tensorTasks S S').length = S.length * S'.length ∧
      ∀ d d' : ℕ, D.DegreeAtMost d → E.DegreeAtMost d' → C.DegreeAtMost (d + d')) ∧
  (∀ (mode : Mode) (T S T' S' : Tasks)
    (D : SLPackingData T S) (E : SLPackingData T' S'), D.Valid mode → E.Valid mode →
    ∃ C : SLPackingData (tensorTasks T T') (tensorTasks S S'), C.Valid mode ∧
      (tensorTasks T T').length = T.length * T'.length ∧
      (tensorTasks S S').length = S.length * S'.length ∧
      ∀ d d' : ℕ, D.DegreeAtMost d → E.DegreeAtMost d' → C.DegreeAtMost (d + d')) ∧
  (∀ P Q : SelectedProduct, (P.tensor Q).effort = P.effort * Q.effort) ∧
  (∀ T S T' S' : Tasks, 0 < totalEffort S → 0 < totalEffort S' →
    compression (tensorTasks T T') (tensorTasks S S') = compression T S * compression T' S') :=
  ⟨part1, part2, effort_tensor, fun T S T' S' _ _ => part4 T S T' S'⟩
