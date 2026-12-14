-- Prove2me | solution 1 for SeedRecyclingDL.Codes.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:51:49.53607+00:00
-- url     : https://prove2.me/submissions/aee5f424-df28-477f-b566-68caf2ef0e2e

import Definitions.hex_6d.hex_c2.Def_SeedRecyclingDL_Codes_Execution

set_option autoImplicit false

open SeedRecyclingDL.Codes

namespace P2M_d06f55b1



open SeedRecyclingDL.Codes

/-! ### Words, values, binary representations -/

lemma value_foldl (u : Word) (z : ℕ) :
    u.foldl (fun z a => 2 * z + a.val) z = z * 2 ^ u.length + value u := by
  induction u generalizing z with
  | nil => simp [value]
  | cons b u ih =>
    simp only [List.foldl_cons, value, List.length_cons]
    rw [ih, ih (2 * 0 + b.val)]
    ring

lemma value_cons (b : Bit) (u : Word) : value (b :: u) = b.val * 2 ^ u.length + value u := by
  have := value_foldl u (2 * 0 + b.val)
  simp only [value, List.foldl_cons] at this ⊢
  rw [this]; ring

lemma value_lt (u : Word) : value u < 2 ^ u.length := by
  induction u with
  | nil => simp [value]
  | cons b u ih =>
    rw [value_cons, List.length_cons, pow_succ]
    have : b.val ≤ 1 := by omega
    nlinarith

lemma value_inj : ∀ {u v : Word}, u.length = v.length → value u = value v → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: u, b :: v, h, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [value_cons, value_cons, h] at hv
    have hu := value_lt u
    have hv' := value_lt v
    rw [h] at hu
    have ha : a = b := by
      have h1 : a.val ≤ 1 := by omega
      have h2 : b.val ≤ 1 := by omega
      apply Fin.ext
      rcases Nat.lt_or_ge a.val b.val with hab | hab
      · exfalso
        have : a.val + 1 ≤ b.val := hab
        nlinarith
      · rcases Nat.lt_or_ge b.val a.val with hba | hba
        · exfalso; nlinarith
        · omega
    subst ha
    have : value u = value v := by omega
    rw [value_inj h this]

lemma binary_eq_map (w N : ℕ) : binary w N =
    (List.range w).map (fun i => (⟨(N / 2 ^ (w - 1 - i)) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) := by
  simp only [binary, EditMulticoloring.Code.repr]
  rw [← List.filterMap_eq_map]
  congr 1
  funext i
  simp [Nat.mod_lt]
  omega

lemma binary_length (w N : ℕ) : (binary w N).length = w := by
  rw [binary_eq_map]; simp

lemma binary_value (u : Word) : binary u.length (value u) = u := by
  induction u with
  | nil => simp [binary_eq_map]
  | cons b u ih =>
    rw [binary_eq_map] at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hlt := value_lt u
    have hb : b.val ≤ 1 := by omega
    congr 1
    · apply Fin.ext
      simp only [Nat.add_sub_cancel, Nat.sub_zero, value_cons]
      rw [show b.val * 2 ^ u.length + value u = value u + b.val * 2 ^ u.length by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt]
      simp; omega
    · conv_rhs => rw [← ih]
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp, Fin.mk.injEq, value_cons]
      have e : u.length + 1 - 1 - (i + 1) = u.length - 1 - i := by omega
      rw [e]
      have e2 : 2 ^ u.length = 2 ^ (u.length - 1 - i) * 2 ^ (i + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e2, show b.val * (2 ^ (u.length - 1 - i) * 2 ^ (i + 1)) + value u =
        value u + (b.val * 2 ^ (i + 1)) * 2 ^ (u.length - 1 - i) by ring,
        Nat.add_mul_div_right _ _ (by positivity)]
      rw [Nat.add_mod]
      simp [pow_succ, Nat.mul_mod, Nat.mul_assoc]

lemma allWords_succ (n : ℕ) : allWords (n + 1) =
    (allWords n).map (fun w => (0 : Bit) :: w) ++ (allWords n).map (fun w => (1 : Bit) :: w) := by
  simp [allWords, EditMulticoloring.Code.words, List.finRange_succ]

lemma allWords_length (n : ℕ) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => simp [allWords, EditMulticoloring.Code.words]
  | succ n ih => rw [allWords_succ]; simp [ih, pow_succ]; ring

lemma allWords_get (n : ℕ) : ∀ (j : ℕ) (hj : j < (allWords n).length),
    ((allWords n)[j]).length = n ∧ value (allWords n)[j] = j := by
  induction n with
  | zero =>
    intro j hj
    simp [allWords, EditMulticoloring.Code.words] at hj
    subst hj
    simp [allWords, EditMulticoloring.Code.words, value]
  | succ n ih =>
    intro j hj
    have hl := allWords_length n
    simp only [allWords_succ, List.getElem_append, List.length_map, List.getElem_map]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih j h
      refine ⟨by simp [h1], ?_⟩
      rw [value_cons, h2]; simp
    · have hj' : j - (allWords n).length < (allWords n).length := by
        rw [allWords_succ] at hj; simp at hj; omega
      obtain ⟨h1, h2⟩ := ih _ hj'
      refine ⟨by simp [h1], ?_⟩
      rw [value_cons, h2, h1, hl]; simp; rw [hl] at h; omega



open SeedRecyclingDL.Codes

/-! ### Lists: eraseDups, filter indices, binary search -/

theorem eraseDups_props {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Sublist l ∧ l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      have hlen : (as.filter fun b => !b == a).length < n := by
        rw [← h, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      obtain ⟨h1, h2⟩ := ih _ hlen _ rfl
      refine ⟨(h1.trans List.filter_sublist).cons_cons a, ?_⟩
      refine List.nodup_cons.mpr ⟨?_, h2⟩
      intro hmem
      have := List.mem_eraseDups.mp hmem
      simp at this

theorem filter_getElem_spec {α : Type} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ) (hn : n < (l.filter p).length),
      ∃ j, ∃ hj : j < l.length, (l.filter p)[n] = l[j] ∧ p l[j] = true ∧
        ((l.take j).filter p).length = n
  | [], n, hn => by simp at hn
  | a :: l, n, hn => by
    by_cases ha : p a = true
    · have hf : (a :: l).filter p = a :: l.filter p := List.filter_cons_of_pos ha
      cases n with
      | zero =>
        refine ⟨0, by simp, ?_, ha, by simp⟩
        simp only [hf]; rfl
      | succ n =>
        have hn' : n < (l.filter p).length := by
          rw [hf] at hn; simpa using hn
        obtain ⟨j, hj, h1, h2, h3⟩ := filter_getElem_spec p l n hn'
        refine ⟨j + 1, by simp; omega, ?_, by simpa using h2, ?_⟩
        · simp only [hf, List.getElem_cons_succ]; exact h1
        · simp [List.take_succ_cons, List.filter_cons_of_pos ha, h3]
    · have hf : (a :: l).filter p = l.filter p := List.filter_cons_of_neg ha
      have hn' : n < (l.filter p).length := by rw [hf] at hn; exact hn
      obtain ⟨j, hj, h1, h2, h3⟩ := filter_getElem_spec p l n hn'
      refine ⟨j + 1, by simp; omega, ?_, by simpa using h2, ?_⟩
      · simp only [hf, List.getElem_cons_succ]; exact h1
      · simp [List.take_succ_cons, List.filter_cons_of_neg ha, h3]

theorem filter_lt_length_of_split (B : List ℕ) (t lo : ℕ) (hlo : lo ≤ B.length)
    (h1 : ∀ i (h : i < B.length), i < lo → B[i] < t)
    (h2 : ∀ i (h : i < B.length), lo ≤ i → t ≤ B[i]) :
    (B.filter (fun b => decide (b < t))).length = lo := by
  have hsplit : B = B.take lo ++ B.drop lo := (List.take_append_drop lo B).symm
  rw [hsplit, List.filter_append]
  have hA : (B.take lo).filter (fun b => decide (b < t)) = B.take lo := by
    rw [List.filter_eq_self]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take]
    simpa using h1 i (by omega) (by omega)
  have hB : (B.drop lo).filter (fun b => decide (b < t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_drop] at hi
    rw [List.getElem_drop]
    simpa using h2 (lo + i) (by omega) (by omega)
  rw [hA, hB, List.append_nil, List.length_take]
  omega

theorem lbs_spec (B : List ℕ) (t : ℕ) (hB : B.Pairwise (· < ·)) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi ≤ B.length → hi - lo < 2 ^ fuel →
      (∀ i (h : i < B.length), i < lo → B[i] < t) →
      (∀ i (h : i < B.length), hi ≤ i → t ≤ B[i]) →
      (lowerBoundSearch B.toArray t fuel lo hi).1 = (B.filter (fun b => decide (b < t))).length := by
  have hmono : ∀ i j (hi : i < B.length) (hj : j < B.length), i ≤ j → B[i] ≤ B[j] := by
    intro i j hi hj hij
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact le_of_lt (List.pairwise_iff_getElem.mp hB i j hi hj h)
    · subst h; exact le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlohi hhi hlt h1 h2
    have : hi = lo := by simp at hlt; omega
    subst this
    simp only [lowerBoundSearch]
    exact (filter_lt_length_of_split B t hi hhi h1 h2).symm
  | succ fuel ih =>
    intro lo hi hlohi hhi hlt h1 h2
    simp only [lowerBoundSearch]
    split_ifs with hge hc
    · have : hi = lo := by omega
      subst this
      exact (filter_lt_length_of_split B t hi hhi h1 h2).symm
    · have hmid : (lo + hi) / 2 < B.length := by omega
      have hget : (B.toArray[(lo + hi) / 2]?).getD 0 = B[(lo + hi) / 2] := by
        simp [List.getElem?_eq_getElem hmid]
      rw [hget] at hc
      dsimp only
      apply ih
      · omega
      · exact hhi
      · rw [pow_succ] at hlt; omega
      · intro i hi' hil
        exact lt_of_le_of_lt (hmono i _ hi' hmid (by omega)) hc
      · exact h2
    · have hmid : (lo + hi) / 2 < B.length := by omega
      have hget : (B.toArray[(lo + hi) / 2]?).getD 0 = B[(lo + hi) / 2] := by
        simp [List.getElem?_eq_getElem hmid]
      rw [hget] at hc
      dsimp only
      apply ih
      · omega
      · omega
      · rw [pow_succ] at hlt; omega
      · exact h1
      · intro i hi' hil
        push_neg at hc
        exact le_trans hc (hmono _ i hmid hi' hil)

theorem rankIndex_spec (B : List ℕ) (hB : B.Pairwise (· < ·)) (t : ℕ) (ht : t ∉ B) :
    (rankIndex B t).1 = some (t + 1 - (B.filter (fun b => decide (b < t))).length) := by
  unfold rankIndex
  have hlen : B.length - 0 < 2 ^ (B.length.log2 + 2) := by
    have := @Nat.lt_log2_self B.length
    rw [pow_succ]; omega
  have hspec := lbs_spec B t hB (B.length.log2 + 2) 0 B.length (Nat.zero_le _) le_rfl hlen
    (fun i _ h => absurd h (Nat.not_lt_zero _)) (fun i h hle => absurd h (by omega))
  simp only
  rw [if_neg, hspec]
  intro h
  exact ht (List.mem_of_getElem? h)

/-! ### Gray code -/

def gray (i : ℕ) : ℕ := i ^^^ (i / 2)

theorem gray_lt {w i : ℕ} (h : i < 2 ^ w) : gray i < 2 ^ w :=
  Nat.xor_lt_two_pow h (lt_of_le_of_lt (Nat.div_le_self _ _) h)

theorem gray_inj {i j : ℕ} (h : gray i = gray j) : i = j := by
  have hb : ∀ n, (i.testBit n != i.testBit (n + 1)) = (j.testBit n != j.testBit (n + 1)) := by
    intro n
    have := congrArg (fun x => Nat.testBit x n) h
    simpa [gray, Nat.testBit_xor, Nat.testBit_div_two] using this
  have hbig : ∀ n, i + j < 2 ^ n → i.testBit n = j.testBit n := by
    intro n hn
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  have key : ∀ d n, i + j < 2 ^ (n + d) → i.testBit n = j.testBit n := by
    intro d
    induction d with
    | zero => intro n hn; exact hbig n (by simpa using hn)
    | succ d ihd =>
      intro n hn
      have h1 : i.testBit (n + 1) = j.testBit (n + 1) := ihd (n + 1) (by
        rw [show n + 1 + d = n + (d + 1) by omega]; exact hn)
      have h2 := hb n
      rw [h1] at h2
      revert h2
      cases i.testBit n <;> cases j.testBit n <;> cases j.testBit (n + 1) <;> simp
  apply Nat.eq_of_testBit_eq
  intro n
  apply key (i + j) n
  calc i + j < 2 ^ (i + j) := Nat.lt_two_pow_self
    _ ≤ 2 ^ (n + (i + j)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem gray_surj (w y : ℕ) (hy : y < 2 ^ w) : ∃ i, i < 2 ^ w ∧ gray i = y := by
  classical
  have hsub : (Finset.range (2 ^ w)).image gray ⊆ Finset.range (2 ^ w) := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_range] at hz ⊢
    obtain ⟨i, hi, rfl⟩ := hz
    exact gray_lt hi
  have hcard : ((Finset.range (2 ^ w)).image gray).card = (Finset.range (2 ^ w)).card :=
    Finset.card_image_of_injective _ (fun a b h => gray_inj h)
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have : y ∈ (Finset.range (2 ^ w)).image gray := by rw [heq]; simpa using hy
  simpa using this



open SeedRecyclingDL.Codes Polynomial

/-- The absolute trace, written as a sum of Frobenius powers. -/
def Tr {F : Type} [Field F] (k : ℕ) (y : F) : F := ∑ j ∈ Finset.range k, y ^ (2 ^ j)

section trace

variable {F : Type} [Field F] [Fintype F]

lemma Tr_add [CharP F 2] (k : ℕ) (a b : F) : Tr k (a + b) = Tr k a + Tr k b := by
  simp only [Tr, add_pow_char_pow, Finset.sum_add_distrib]

lemma Tr_zero (k : ℕ) : Tr k (0 : F) = 0 := by
  simp [Tr]

def TrHom [CharP F 2] (k : ℕ) : F →+ F where
  toFun := Tr k
  map_zero' := Tr_zero k
  map_add' := Tr_add k

lemma Tr_sq [CharP F 2] (k : ℕ) (hcard : Fintype.card F = 2 ^ k) (y : F) :
    Tr k y ^ 2 = Tr k y := by
  unfold Tr
  rw [sum_pow_char]
  have h1 := Finset.sum_range_succ' (fun j => y ^ (2 ^ j)) k
  have h2 := Finset.sum_range_succ (fun j => y ^ (2 ^ j)) k
  have h3 : y ^ (2 ^ k) = y := by rw [← hcard, FiniteField.pow_card]
  have h4 : ∑ j ∈ Finset.range k, (y ^ 2 ^ j) ^ 2 = ∑ j ∈ Finset.range k, y ^ 2 ^ (j + 1) := by
    apply Finset.sum_congr rfl; intro j _; rw [← pow_mul, pow_succ]
  rw [h4]
  simp only [pow_zero, pow_one] at h1
  rw [h3] at h2
  linear_combination h2 - h1

lemma Tr_mem [CharP F 2] (k : ℕ) (hcard : Fintype.card F = 2 ^ k) (y : F) :
    Tr k y = 0 ∨ Tr k y = 1 := by
  have h := Tr_sq k hcard y
  have : Tr k y * (Tr k y - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

lemma Tr_exists_ne_zero (k : ℕ) (hk : 0 < k) (hcard : Fintype.card F = 2 ^ k) :
    ∃ y : F, Tr k y ≠ 0 := by
  classical
  by_contra hall
  push_neg at hall
  set Q : F[X] := ∑ j ∈ Finset.range k, X ^ (2 ^ j) with hQ
  have hQeval : ∀ y, Q.eval y = Tr k y := by
    intro y; simp [hQ, Tr, eval_finsetSum]
  have hdeg : Q.natDegree ≤ 2 ^ (k - 1) := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by simp at hj; omega)
  have hcoeff : Q.coeff (2 ^ (k - 1)) = 1 := by
    rw [hQ, finsetSum_coeff, Finset.sum_eq_single (k - 1)]
    · simp
    · intro j _ hne
      rw [coeff_X_pow, if_neg]
      intro h
      exact hne (Nat.pow_right_injective (le_refl 2) h).symm
    · intro h; simp at h; omega
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h] at hcoeff; simp at hcoeff
  have hroots : (Finset.univ : Finset F) ⊆ Q.roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, hQeval]
    exact hall y
  have h1 := Finset.card_le_card hroots
  have h2 := Multiset.toFinset_card_le Q.roots
  have h3 := card_roots' Q
  rw [Finset.card_univ, hcard] at h1
  have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

end trace

section polys

variable {F : Type} [Field F]

lemma eval_mod_of_root {G q : F[X]} {α : F} (hα : G.IsRoot α) : (q % G).eval α = q.eval α := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_mul, hα.eq_zero, zero_mul, sub_zero]

lemma ss_dvd (R : F[X]) : ∀ (b : ℕ) (S : F[X]), R ∣ S ^ (2 ^ b) - successiveSquares R b S
  | 0, S => by
    simp only [successiveSquares, pow_zero, pow_one]
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    exact ⟨S / R, by ring⟩
  | b + 1, S => by
    simp only [successiveSquares]
    have ih := ss_dvd R b ((S * S) % R)
    have h2 : R ∣ S ^ (2 ^ (b + 1)) - ((S * S) % R) ^ (2 ^ b) := by
      rw [pow_succ', pow_mul, sq]
      refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact ⟨S * S / R, by ring⟩
    have := dvd_add h2 ih
    rwa [sub_add_sub_cancel] at this

noncomputable def trStep (G : F[X]) (acc : F[X] × F[X]) (_ : ℕ) : F[X] × F[X] :=
  (acc.1 + acc.2, (acc.2 * acc.2) % G)

lemma trFold_eval (G : F[X]) (β α : F) (hα : G.IsRoot α) (n : ℕ) :
    ((List.range n).foldl (trStep G) ((0 : F[X]), (C β * X) % G)).1.eval α =
        ∑ j ∈ Finset.range n, (β * α) ^ (2 ^ j) ∧
      ((List.range n).foldl (trStep G) ((0 : F[X]), (C β * X) % G)).2.eval α =
        (β * α) ^ (2 ^ n) := by
  induction n with
  | zero => simp [eval_mod_of_root hα]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [trStep]
      rw [eval_add, h1, h2, Finset.sum_range_succ]
    · simp only [trStep]
      rw [eval_mod_of_root hα, eval_mul, h2, ← sq, ← pow_mul, pow_succ]

lemma trace_eval (b : ℕ) (G : F[X]) (β α : F) (hα : G.IsRoot α) :
    (tracePolynomial b G β).eval α = Tr b (β * α) :=
  (trFold_eval G β α hα b).1

lemma isRoot_normalize [NormalizationMonoid F[X]] {q : F[X]} {α : F} : (normalize q).IsRoot α ↔ q.IsRoot α := by
  rw [← dvd_iff_isRoot, ← dvd_iff_isRoot, dvd_normalize_iff]

lemma isRoot_gcd [DecidableEq F[X]] {a b : F[X]} {α : F} :
    (EuclideanDomain.gcd a b).IsRoot α ↔ a.IsRoot α ∧ b.IsRoot α := by
  rw [← dvd_iff_isRoot, ← dvd_iff_isRoot, ← dvd_iff_isRoot]
  constructor
  · intro h
    exact ⟨h.trans (EuclideanDomain.gcd_dvd_left a b), h.trans (EuclideanDomain.gcd_dvd_right a b)⟩
  · rintro ⟨h1, h2⟩
    exact EuclideanDomain.dvd_gcd h1 h2

lemma isRoot_of_dvd {f g : F[X]} {α : F} (hfg : f ∣ g) (h : f.IsRoot α) : g.IsRoot α := by
  rw [← dvd_iff_isRoot] at h ⊢
  exact h.trans hfg

lemma natDegree_pos_of_root {q : F[X]} (hq : q ≠ 0) {α : F} (h : q.IsRoot α) :
    0 < q.natDegree := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
  · exfalso
    rw [eq_C_of_natDegree_eq_zero h0] at h hq
    simp only [IsRoot.def, eval_C] at h
    exact hq (by rw [h]; simp)
  · exact h0

lemma root_of_natDegree_one {f : F[X]} (hf : f.natDegree = 1) (α : F) :
    f.IsRoot α ↔ α = -f.coeff 0 / f.coeff 1 := by
  have h1 : f.coeff 1 ≠ 0 := by
    have : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
    rwa [leadingCoeff, hf] at this
  have hf' := eq_X_add_C_of_natDegree_le_one (le_of_eq hf)
  rw [IsRoot.def]
  conv_lhs => rw [hf']
  simp only [eval_add, eval_mul, eval_C, eval_X]
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; rw [h]; field_simp; ring

lemma natDegree_eq_one_of_dvd [Fintype F] {f : F[X]} (hf0 : 0 < f.natDegree)
    (hdvd : f ∣ X ^ (Fintype.card F) - X) (hroots : ∀ α β, f.IsRoot α → f.IsRoot β → α = β) :
    f.natDegree = 1 := by
  classical
  have hQ0 : (X ^ Fintype.card F - X : F[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  obtain ⟨h, hh⟩ := hdvd
  have hf : f ≠ 0 := by rintro rfl; simp at hf0
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hQ0 hh
  have hdeg : (X ^ Fintype.card F - X : F[X]).natDegree = f.natDegree + h.natDegree := by
    rw [hh, natDegree_mul hf hh0]
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card] at hdeg
  have hr : (X ^ Fintype.card F - X : F[X]).roots = f.roots + h.roots := by
    rw [hh, roots_mul (hh ▸ hQ0)]
  have hcardr : Multiset.card (X ^ Fintype.card F - X : F[X]).roots = Fintype.card F := by
    rw [FiniteField.roots_X_pow_card_sub_X]; simp
  rw [hr, Multiset.card_add] at hcardr
  have h1 := card_roots' f
  have h2 := card_roots' h
  have hcf : Multiset.card f.roots = f.natDegree := by omega
  have hnd : f.roots.Nodup := by
    have : f.roots ≤ (X ^ Fintype.card F - X : F[X]).roots := by
      rw [hr]; exact Multiset.le_add_right _ _
    rw [FiniteField.roots_X_pow_card_sub_X] at this
    exact Multiset.nodup_of_le this Finset.univ.nodup
  have hle : f.roots.toFinset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Multiset.mem_toFinset, mem_roots hf] at ha hb
    exact hroots a b ha hb
  rw [Multiset.toFinset_card_of_nodup hnd] at hle
  omega

end polys



open SeedRecyclingDL.Codes

section coords

variable {F : Type} [Field F] [Fintype F] (P : FieldPresentation F)

lemma symm_eq (c : Fin P.k → Fin P.p) :
    P.coordinates.symm c = ∑ i, P.scalar ((c i : ℕ) : ZMod P.p) * P.generator ^ i.val := by
  have h := P.reconstruct (P.coordinates.symm c)
  simpa using h

lemma coord_add_val (x y : F) (i : Fin P.k) :
    (P.coordinates (x + y) i).val =
      ((P.coordinates x i).val + (P.coordinates y i).val) % P.p := by
  set c : Fin P.k → Fin P.p := fun i =>
    ⟨((P.coordinates x i).val + (P.coordinates y i).val) % P.p, Nat.mod_lt _ P.prime.pos⟩ with hc
  have hx := P.reconstruct x
  have hy := P.reconstruct y
  have : P.coordinates.symm c = x + y := by
    rw [symm_eq]
    calc ∑ i, P.scalar ((c i : ℕ) : ZMod P.p) * P.generator ^ i.val
        = ∑ i, (P.scalar ((P.coordinates x i : ℕ) : ZMod P.p) * P.generator ^ i.val +
            P.scalar ((P.coordinates y i : ℕ) : ZMod P.p) * P.generator ^ i.val) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [hc, ZMod.natCast_mod, Nat.cast_add, map_add, add_mul]
      _ = x + y := by rw [Finset.sum_add_distrib, ← hx, ← hy]
  rw [← this, Equiv.apply_symm_apply]

variable (hp : P.p = 2)
include hp

lemma coord_lt_two (x : F) (i : Fin P.k) : (P.coordinates x i).val < 2 := by
  have := (P.coordinates x i).isLt; omega

lemma coord_sub_eq_zero (u u' : F) (i : Fin P.k) :
    (P.coordinates (u - u') i).val = 0 ↔ (P.coordinates u i).val = (P.coordinates u' i).val := by
  have h := coord_add_val P u' (u - u') i
  rw [add_sub_cancel] at h
  have h1 := coord_lt_two P hp u i
  have h2 := coord_lt_two P hp u' i
  have h3 := coord_lt_two P hp (u - u') i
  simp only [hp] at h
  omega

lemma fieldBits_length (a : F) : (fieldBits P a).length = P.k := by
  simp [fieldBits]

lemma fieldBits_getElem (a : F) (i : ℕ) (hi : i < (fieldBits P a).length) :
    ((fieldBits P a)[i]).val = (P.coordinates a ⟨i, by simpa [fieldBits] using hi⟩).val := by
  have := coord_lt_two P hp a ⟨i, by simpa [fieldBits] using hi⟩
  simp [fieldBits]
  omega

lemma fromBits_fieldBits (a : F) : fromBits P (fieldBits P a) = a := by
  unfold fromBits
  rw [Equiv.symm_apply_eq]
  funext i
  apply Fin.ext
  have := coord_lt_two P hp a i
  simp [fieldBits, hp]
  omega

lemma coord_fromBits (u : Word) (i : Fin P.k) :
    (P.coordinates (fromBits P u) i).val = ((u[i.val]?).getD 0).val := by
  unfold fromBits
  rw [Equiv.apply_symm_apply]
  have : ((u[i.val]?).getD 0).val < 2 := ((u[i.val]?).getD 0).isLt
  simp only [hp]
  omega

lemma fieldBits_fromBits (u : Word) (hu : u.length = P.k) : fieldBits P (fromBits P u) = u := by
  apply List.ext_getElem
  · rw [fieldBits_length P hp, hu]
  · intro i h1 h2
    apply Fin.ext
    rw [fieldBits_getElem P hp, coord_fromBits P hp]
    simp [List.getElem?_eq_getElem h2]

lemma fieldIndex_inj {a b : F} (h : fieldIndex P a = fieldIndex P b) : a = b := by
  unfold fieldIndex at h
  have := value_inj (by rw [fieldBits_length P hp, fieldBits_length P hp]) h
  rw [← fromBits_fieldBits P hp a, ← fromBits_fieldBits P hp b, this]

end coords



section C1main

variable {F : Type} [Field F] [Fintype F] (P : FieldPresentation F) (hp : P.p = 2)
include hp

open Polynomial

lemma two_eq_zero : (2 : F) = 0 := by
  have h1 : ((P.p : ℕ) : ZMod P.p) = 0 := ZMod.natCast_self P.p
  have h2 := congrArg P.scalar h1
  rw [map_natCast, map_zero] at h2
  simp only [hp] at h2
  exact_mod_cast h2

lemma charTwo : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (two_eq_zero P hp)

lemma card_eq : Fintype.card F = 2 ^ P.k := by rw [P.cardinality, hp]

lemma scalar_mem (c : Fin P.p) :
    P.scalar ((c : ℕ) : ZMod P.p) = 0 ∨ P.scalar ((c : ℕ) : ZMod P.p) = 1 := by
  rw [map_natCast]
  have : (c : ℕ) < 2 := by have := c.isLt; omega
  rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 by omega) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

lemma Tr_sep (α β : F)
    (h : ∀ i < P.k, Tr P.k (P.generator ^ i * α) = Tr P.k (P.generator ^ i * β)) : α = β := by
  haveI := charTwo P hp
  by_contra hne
  have hδ : α - β ≠ 0 := sub_ne_zero.mpr hne
  have h0 : ∀ i < P.k, Tr P.k (P.generator ^ i * (α - β)) = 0 := by
    intro i hi
    have := Tr_add P.k (P.generator ^ i * (α - β)) (P.generator ^ i * β)
    rw [show P.generator ^ i * (α - β) + P.generator ^ i * β = P.generator ^ i * α by ring,
      h i hi] at this
    linear_combination -this
  have hall : ∀ y : F, Tr P.k (y * (α - β)) = 0 := by
    intro y
    rw [P.reconstruct y, Finset.sum_mul]
    change TrHom P.k _ = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rcases scalar_mem P hp (P.coordinates y i) with hs | hs
    · rw [hs]; simp [TrHom, Tr_zero]
    · rw [hs, one_mul]; exact h0 i.val i.isLt
  obtain ⟨y0, hy0⟩ := Tr_exists_ne_zero P.k P.positiveDegree (card_eq P hp)
  have := hall (y0 * (α - β)⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hδ, mul_one] at this
  exact hy0 this

/-- Invariant of the trace-splitting loop. -/
def SplitInv (G : F[X]) (i : ℕ) (fs : List F[X]) : Prop :=
  (∀ f ∈ fs, 0 < f.natDegree ∧ f ∣ G ∧ ∀ α β, f.IsRoot α → f.IsRoot β → ∀ j < i,
      Tr P.k (P.generator ^ j * α) = Tr P.k (P.generator ^ j * β)) ∧
  (∀ α, G.IsRoot α → ∃ f ∈ fs, f.IsRoot α)

omit hp in
lemma Inv_init (G : F[X]) (hG : 0 < G.natDegree) : SplitInv P G 0 [G] := by
  refine ⟨?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact ⟨hG, dvd_rfl, fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro α hα; exact ⟨G, by simp, hα⟩

lemma Inv_step (G : F[X]) (i : ℕ) (fs : List F[X]) (hinv : SplitInv P G i fs) :
    SplitInv P G (i + 1) (splitFactors (tracePolynomial P.k G (P.generator ^ i)) fs) := by
  classical
  haveI := charTwo P hp
  have hcard := card_eq P hp
  set H := tracePolynomial P.k G (P.generator ^ i) with hH
  have hHeval : ∀ α, G.IsRoot α → H.eval α = Tr P.k (P.generator ^ i * α) :=
    fun α hα => trace_eval P.k G _ α hα
  obtain ⟨hA, hB⟩ := hinv
  refine ⟨?_, ?_⟩
  · intro g hg
    unfold splitFactors at hg
    rw [List.mem_flatMap] at hg
    obtain ⟨f, hf, hgf⟩ := hg
    obtain ⟨hf0, hfG, hfT⟩ := hA f hf
    split_ifs at hgf with hdeg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgf
      subst hgf
      refine ⟨hf0, hfG, ?_⟩
      intro α β hα hβ j _
      have h1 : g.natDegree = 1 := by omega
      rw [root_of_natDegree_one h1] at hα hβ
      rw [hα, hβ]
    · rw [List.mem_filter] at hgf
      obtain ⟨hmem, hpos⟩ := hgf
      have hpos' : 0 < g.natDegree := by simpa using hpos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨hpos', (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f H)).trans hfG, ?_⟩
        intro α β hα hβ j hj
        rw [isRoot_normalize, isRoot_gcd] at hα hβ
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hfT α β hα.1 hβ.1 j hj
        · have hαG : G.IsRoot α := isRoot_of_dvd hfG hα.1
          have hβG : G.IsRoot β := isRoot_of_dvd hfG hβ.1
          rw [← hHeval α hαG, ← hHeval β hβG, hα.2.eq_zero, hβ.2.eq_zero]
      · refine ⟨hpos', (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f (H + 1))).trans hfG, ?_⟩
        intro α β hα hβ j hj
        rw [isRoot_normalize, isRoot_gcd] at hα hβ
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hfT α β hα.1 hβ.1 j hj
        · have hαG : G.IsRoot α := isRoot_of_dvd hfG hα.1
          have hβG : G.IsRoot β := isRoot_of_dvd hfG hβ.1
          have e1 := hα.2.eq_zero
          have e2 := hβ.2.eq_zero
          rw [eval_add, eval_one, hHeval α hαG] at e1
          rw [eval_add, eval_one, hHeval β hβG] at e2
          linear_combination e1 - e2
  · intro α hα
    obtain ⟨f, hf, hfα⟩ := hB α hα
    obtain ⟨hf0, hfG, _⟩ := hA f hf
    have hfne : f ≠ 0 := by rintro rfl; simp at hf0
    by_cases hdeg : f.natDegree ≤ 1
    · refine ⟨f, ?_, hfα⟩
      unfold splitFactors
      rw [List.mem_flatMap]
      exact ⟨f, hf, by rw [if_pos hdeg]; simp⟩
    · rcases Tr_mem P.k hcard (P.generator ^ i * α) with h0 | h1
      · have hgα : (normalize (EuclideanDomain.gcd f H)).IsRoot α := by
          rw [isRoot_normalize, isRoot_gcd]
          exact ⟨hfα, by rw [IsRoot.def, hHeval α hα, h0]⟩
        have hg0 : normalize (EuclideanDomain.gcd f H) ≠ 0 := by
          rw [Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]
          exact fun h => hfne h.1
        refine ⟨_, ?_, hgα⟩
        unfold splitFactors
        rw [List.mem_flatMap]
        refine ⟨f, hf, ?_⟩
        rw [if_neg hdeg, List.mem_filter]
        exact ⟨by simp, by simpa using natDegree_pos_of_root hg0 hgα⟩
      · have hgα : (normalize (EuclideanDomain.gcd f (H + 1))).IsRoot α := by
          rw [isRoot_normalize, isRoot_gcd]
          refine ⟨hfα, ?_⟩
          rw [IsRoot.def, eval_add, eval_one, hHeval α hα, h1]
          exact two_eq_zero P hp ▸ (by norm_num : (1 : F) + 1 = 2)
        have hg0 : normalize (EuclideanDomain.gcd f (H + 1)) ≠ 0 := by
          rw [Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]
          exact fun h => hfne h.1
        refine ⟨_, ?_, hgα⟩
        unfold splitFactors
        rw [List.mem_flatMap]
        refine ⟨f, hf, ?_⟩
        rw [if_neg hdeg, List.mem_filter]
        exact ⟨by simp, by simpa using natDegree_pos_of_root hg0 hgα⟩

lemma Inv_fold (G : F[X]) (hG : 0 < G.natDegree) : ∀ n : ℕ,
    SplitInv P G n ((List.range n).foldl
      (fun fs i => splitFactors (tracePolynomial P.k G (P.generator ^ i)) fs) [G])
  | 0 => Inv_init P G hG
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact Inv_step P hp G n _ (Inv_fold G hG n)

theorem procC1_spec (R : F[X]) (hR : R ≠ 0) (α : F) : α ∈ procedureC1 P R ↔ R.IsRoot α := by
  classical
  haveI := charTwo P hp
  have hcard := card_eq P hp
  unfold procedureC1
  dsimp only
  split_ifs with h0 hG0
  · simp only [List.not_mem_nil, false_iff]
    intro hroot
    rw [eq_C_of_natDegree_eq_zero h0] at hroot hR
    simp only [IsRoot.def, eval_C] at hroot
    exact hR (by rw [hroot]; simp)
  all_goals
    set S := successiveSquares R P.k X with hS
    have hSα : ∀ α, R.IsRoot α → S.eval α = α := by
      intro α hα
      obtain ⟨c, hc⟩ := ss_dvd R P.k X
      have h1 : (X ^ (2 ^ P.k) - S).eval α = 0 := by rw [hc, eval_mul, hα.eq_zero, zero_mul]
      rw [eval_sub, eval_pow, eval_X, sub_eq_zero] at h1
      rw [← h1, ← hcard, FiniteField.pow_card]
    have hGroot : ∀ α, (normalize (EuclideanDomain.gcd R (S - X))).IsRoot α ↔ R.IsRoot α := by
      intro α
      rw [isRoot_normalize, isRoot_gcd]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩; rw [IsRoot.def, eval_sub, eval_X, hSα α h, sub_self]
    have hGne : normalize (EuclideanDomain.gcd R (S - X)) ≠ 0 := by
      rw [Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]
      exact fun h => hR h.1
  · simp only [List.not_mem_nil, false_iff]
    intro hroot
    have hG := (hGroot α).mpr hroot
    have := natDegree_pos_of_root hGne hG
    omega
  · set G := normalize (EuclideanDomain.gcd R (S - X)) with hGdef
    have hGdvd : G ∣ X ^ Fintype.card F - X := by
      rw [hcard]
      have h1 : G ∣ R := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have h2 : G ∣ S - X := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have h3 := h1.trans (ss_dvd R P.k X)
      have := dvd_add h3 h2
      rwa [sub_add_sub_cancel] at this
    obtain ⟨hA, hB⟩ := Inv_fold P hp G (Nat.pos_of_ne_zero hG0) P.k
    have hdeg1 : ∀ f ∈ (List.range P.k).foldl
        (fun fs i => splitFactors (tracePolynomial P.k G (P.generator ^ i)) fs) [G],
        f.natDegree = 1 := by
      intro f hf
      obtain ⟨hf0, hfG, hfT⟩ := hA f hf
      exact natDegree_eq_one_of_dvd hf0 (hfG.trans hGdvd) (fun a b ha hb => Tr_sep P hp a b (hfT a b ha hb))
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨f, hf, hfa⟩
      rw [if_pos (hdeg1 f hf)] at hfa
      simp only [Option.some.injEq] at hfa
      have : f.IsRoot α := (root_of_natDegree_one (hdeg1 f hf) α).mpr hfa.symm
      exact (hGroot α).mp (isRoot_of_dvd (hA f hf).2.1 this)
    · intro hα
      obtain ⟨f, hf, hfα⟩ := hB α ((hGroot α).mpr hα)
      refine ⟨f, hf, ?_⟩
      rw [if_pos (hdeg1 f hf), (root_of_natDegree_one (hdeg1 f hf) α).mp hfα]

end C1main

section ordered

variable {F : Type} [Field F] [Fintype F] (P : FieldPresentation F) (hp : P.p = 2)
include hp

omit hp in
lemma orderedField_length : (orderedField P).length = 2 ^ P.k := by
  simp [orderedField, allWords_length]

lemma orderedField_getElem (j : ℕ) (hj : j < (orderedField P).length) :
    fieldIndex P (orderedField P)[j] = j := by
  have hj' : j < (allWords P.k).length := by simpa [orderedField] using hj
  obtain ⟨h1, h2⟩ := allWords_get P.k j hj'
  simp only [orderedField, List.getElem_map]
  unfold fieldIndex
  rw [fieldBits_fromBits P hp _ h1, h2]

lemma fieldIndex_lt (y : F) : fieldIndex P y < 2 ^ P.k := by
  unfold fieldIndex
  have := value_lt (fieldBits P y)
  rwa [fieldBits_length P hp] at this

lemma orderedField_at (y : F) (h : fieldIndex P y < (orderedField P).length) :
    (orderedField P)[fieldIndex P y] = y :=
  fieldIndex_inj P hp (orderedField_getElem P hp _ h)

lemma mem_orderedField (y : F) : y ∈ orderedField P := by
  have h : fieldIndex P y < (orderedField P).length := by
    rw [orderedField_length]; exact fieldIndex_lt P hp y
  rw [← orderedField_at P hp y h]
  exact List.getElem_mem h

lemma orderedField_nodup : (orderedField P).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  apply Fin.ext
  have := congrArg (fieldIndex P) hij
  simp only [List.get_eq_getElem] at this
  rwa [orderedField_getElem P hp, orderedField_getElem P hp] at this

lemma mem_take_orderedField (j : ℕ) (y : F) :
    y ∈ (orderedField P).take j ↔ fieldIndex P y < j := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [orderedField_getElem P hp]
    omega
  · intro h
    have hlt : fieldIndex P y < (orderedField P).length := by
      rw [orderedField_length]; exact fieldIndex_lt P hp y
    exact ⟨fieldIndex P y, by omega, orderedField_at P hp y hlt⟩

omit hp in
lemma sortFields_mem (raw : List F) (y : F) : y ∈ sortFields P raw ↔ y ∈ raw := by
  classical
  unfold sortFields
  rw [List.mem_eraseDups, List.mem_mergeSort]

omit hp in
lemma sortFields_nodup (raw : List F) : (sortFields P raw).Nodup := by
  classical
  unfold sortFields
  exact (eraseDups_props _).2

lemma sortFields_sorted (raw : List F) :
    ((sortFields P raw).map (fieldIndex P)).Pairwise (· < ·) := by
  classical
  have hnd := sortFields_nodup P raw
  have hsorted : (sortFields P raw).Pairwise (fun a b => fieldIndex P a ≤ fieldIndex P b) := by
    unfold sortFields
    have h1 := List.pairwise_mergeSort (le := fun a b => decide (fieldIndex P a ≤ fieldIndex P b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) raw
    have h2 := (eraseDups_props (raw.mergeSort fun a b => decide (fieldIndex P a ≤ fieldIndex P b))).1
    exact (List.Pairwise.sublist h2 h1).imp (fun h => by simpa using h)
  rw [List.pairwise_map]
  exact (hsorted.and hnd).imp (fun h => lt_of_le_of_ne h.1 (fun he => h.2 (fieldIndex_inj P hp he)))

lemma rank_spec (pb : F → Bool) (raw : List F) (hraw : ∀ y, y ∈ raw ↔ pb y = false)
    (l : List F) (hl : l = (orderedField P).filter pb) (n : ℕ) (hn : n < l.length) :
    (rankIndex ((sortFields P raw).map (fieldIndex P)) (fieldIndex P l[n])).1 = some (n + 1) := by
  subst hl
  obtain ⟨j, hj, hget, hpj, hcount⟩ := filter_getElem_spec pb (orderedField P) n hn
  rw [hget, orderedField_getElem P hp]
  have hnotin : j ∉ (sortFields P raw).map (fieldIndex P) := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hyj⟩ := hmem
    rw [sortFields_mem, hraw] at hy
    have : y = (orderedField P)[j] :=
      fieldIndex_inj P hp (by rw [hyj, orderedField_getElem P hp])
    rw [this, hpj] at hy
    exact Bool.noConfusion hy
  rw [rankIndex_spec _ (sortFields_sorted P hp raw) j hnotin]
  have hB : (((sortFields P raw).map (fieldIndex P)).filter (fun b => decide (b < j))).length
      = (((orderedField P).take j).filter (fun y => !pb y)).length := by
    rw [List.filter_map, List.length_map]
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup ((sortFields_nodup P raw).filter _)
      (((orderedField_nodup P hp).sublist (List.take_sublist _ _)).filter _)]
    intro y
    simp only [List.mem_filter, Function.comp_apply, sortFields_mem, hraw,
      mem_take_orderedField P hp, decide_eq_true_eq]
    cases hpy : pb y <;> simp
  have htot := List.length_eq_length_filter_add (l := (orderedField P).take j) pb
  have htj : ((orderedField P).take j).length = j := by
    rw [List.length_take]; omega
  rw [hB]
  congr 1
  omega

end ordered

section payload

variable {F : Type} [Field F] [Fintype F] (P : FieldPresentation F) (hp : P.p = 2)
include hp

open Polynomial

omit hp in
lemma payload_coeff (m : ℕ) (x : Word) (i : ℕ) :
    (payloadPolynomial P m x).coeff i =
      if i < blockCount m P.k then fromBits P ((x.drop (i * P.k)).take P.k) else 0 := by
  unfold payloadPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

omit hp in
lemma payload_natDegree (m : ℕ) (x : Word) :
    (payloadPolynomial P m x).natDegree ≤ blockCount m P.k - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [payload_coeff, if_neg]
  intro h
  have : blockCount m P.k - 1 < N := by exact_mod_cast hN
  omega

lemma payload_inj (m : ℕ) (x x' : Word) (hx : x.length = m) (hx' : x'.length = m)
    (h : payloadPolynomial P m x = payloadPolynomial P m x') : x = x' := by
  have hk := P.positiveDegree
  apply List.ext_getElem (by rw [hx, hx'])
  intro j hj hj'
  have hi : j / P.k < blockCount m P.k := by
    unfold blockCount
    rw [Nat.div_lt_iff_lt_mul hk]
    have := Nat.lt_div_mul_add (a := m + P.k - 1) hk
    omega
  have hc := congrArg (fun q => q.coeff (j / P.k)) h
  simp only [payload_coeff, if_pos hi] at hc
  have hcoord := congrArg (fun y => (P.coordinates y ⟨j % P.k, Nat.mod_lt _ hk⟩).val) hc
  simp only [coord_fromBits P hp, Fin.val_mk] at hcoord
  have hidx : j / P.k * P.k + j % P.k = j := Nat.div_add_mod' j P.k
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ hk), List.getElem?_take_of_lt (Nat.mod_lt _ hk),
    List.getElem?_drop, List.getElem?_drop, hidx, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hj', Option.getD_some, Option.getD_some] at hcoord
  exact Fin.ext hcoord

lemma payload_sub_ne (m L : ℕ) (Γ : Competitors) (hΓ : ValidCompetitors m L Γ) (x : Word)
    (hx : x.length = m) (x' : Word) (hx' : x' ∈ Γ x) :
    payloadPolynomial P m x - payloadPolynomial P m x' ≠ 0 := by
  obtain ⟨hlen, hne⟩ := (hΓ.2.2 x hx).2 x' hx'
  intro h
  exact hne (payload_inj P hp m x' x hlen hx (sub_eq_zero.mp h).symm)

lemma card_filter_ge (pb : F → Bool) (Bad : Finset F) (hBad : ∀ a, a ∉ Bad → pb a = true) :
    2 ^ P.k - Bad.card ≤ ((orderedField P).filter pb).length := by
  classical
  have hnd : ((orderedField P).filter pb).Nodup := (orderedField_nodup P hp).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : Badᶜ ⊆ ((orderedField P).filter pb).toFinset := by
    intro a ha
    rw [Finset.mem_compl] at ha
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨mem_orderedField P hp a, hBad a ha⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_compl, card_eq P hp] at h1
  exact h1

omit hp in
lemma roots_toFinset_card [DecidableEq F] (p q : F[X]) (n : ℕ) (hp' : p.natDegree ≤ n)
    (hq' : q.natDegree ≤ n) : (p - q).roots.toFinset.card ≤ n :=
  (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le p q).trans (max_le hp' hq')))

omit hp in
lemma goodFirst_eq (m : ℕ) (Γ : Competitors) (x : Word) :
    ∃ pb : F → Bool, goodFirst P m Γ x = (orderedField P).filter pb ∧
      ∀ a, pb a = true ↔ ∀ x' ∈ Γ x,
        (payloadPolynomial P m x).eval a ≠ (payloadPolynomial P m x').eval a := by
  classical
  exact ⟨_, rfl, fun a => by simp⟩

omit hp in
lemma goodSecond_eq (m r : ℕ) (Γ : Competitors) (x : Word) (a : F) :
    ∃ pb : F → Bool, goodSecond P m r Γ x a = (orderedField P).filter pb ∧
      ∀ lam, pb lam = true ↔ ∀ x' ∈ Γ x, project P r (lam * (payloadPolynomial P m x).eval a) ≠
        project P r (lam * (payloadPolynomial P m x').eval a) := by
  classical
  exact ⟨_, rfl, fun lam => by simp⟩

lemma good1_len (m L : ℕ) (Γ : Competitors) (hΓ : ValidCompetitors m L Γ)
    (hbc : 2 * L * blockCount m P.k ≤ 2 ^ P.k) (x : Word) (hx : x.length = m) :
    2 ^ (P.k - 1) ≤ (goodFirst P m Γ x).length := by
  classical
  obtain ⟨pb, hG, hpb⟩ := goodFirst_eq P m Γ x
  rw [hG]
  have hge := card_filter_ge P hp pb
    ((Γ x).biUnion (fun x' => (payloadPolynomial P m x - payloadPolynomial P m x').roots.toFinset))
    (by
      intro a ha
      rw [hpb]
      intro x' hx' he
      apply ha
      rw [Finset.mem_biUnion]
      refine ⟨x', hx', ?_⟩
      rw [Multiset.mem_toFinset, mem_roots (payload_sub_ne P hp m L Γ hΓ x hx x' hx'), IsRoot.def,
        eval_sub, he, sub_self])
  have hcard : ((Γ x).biUnion (fun x' =>
      (payloadPolynomial P m x - payloadPolynomial P m x').roots.toFinset)).card ≤
      L * blockCount m P.k := by
    calc _ ≤ ∑ x' ∈ Γ x, (payloadPolynomial P m x - payloadPolynomial P m x').roots.toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x' ∈ Γ x, blockCount m P.k := by
          apply Finset.sum_le_sum
          intro x' _
          exact (roots_toFinset_card _ _ _ (payload_natDegree P m x)
            (payload_natDegree P m x')).trans (Nat.sub_le _ _)
      _ = (Γ x).card * blockCount m P.k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * blockCount m P.k := Nat.mul_le_mul_right _ (hΓ.2.2 x hx).1
  have hk := P.positiveDegree
  have h2k : 2 ^ P.k = 2 * 2 ^ (P.k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : 2 * L * blockCount m P.k = 2 * (L * blockCount m P.k) := by ring
  omega

end payload

section gray

variable {F : Type} [Field F] [Fintype F] (P : FieldPresentation F) (hp : P.p = 2)
include hp

omit hp in
lemma grayKernel_length (r : ℕ) : (grayKernel P r).length = 2 ^ (P.k - r) := by
  simp [grayKernel]

lemma grayKernel_iff (r : ℕ) (hr : r ≤ P.k) (z : F) :
    z ∈ grayKernel P r ↔ ∀ i : Fin P.k, i.val < r → (P.coordinates z i).val = 0 := by
  unfold grayKernel
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩ j hj
    rw [coord_fromBits P hp, List.getElem?_append_left (by simpa using hj),
      List.getElem?_replicate, if_pos hj]
    rfl
  · intro hz
    have hwlen : ((fieldBits P z).drop r).length = P.k - r := by
      rw [List.length_drop, fieldBits_length P hp]
    obtain ⟨i, hi, hgi⟩ := gray_surj (P.k - r) (value ((fieldBits P z).drop r))
      (by rw [← hwlen]; exact value_lt _)
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    have hx : Nat.xor i (i / 2) = gray i := rfl
    have htake : (fieldBits P z).take r = List.replicate r 0 := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_replicate, fieldBits_length P hp]; omega
      · intro j h1 h2
        rw [List.getElem_take, List.getElem_replicate]
        apply Fin.ext
        rw [fieldBits_getElem P hp]
        have hj : j < r := by simpa using h2
        simpa using hz ⟨j, by omega⟩ hj
    rw [hx, hgi, ← hwlen, binary_value, ← htake, List.take_append_drop, fromBits_fieldBits P hp]

lemma project_eq_iff (r : ℕ) (hr : r ≤ P.k) (u u' : F) :
    project P r u = project P r u' ↔
      ∀ i : Fin P.k, i.val < r → (P.coordinates u i).val = (P.coordinates u' i).val := by
  unfold project
  constructor
  · intro h i hi
    have h1 : i.val < ((fieldBits P u).take r).length := by
      simp only [List.length_take, fieldBits_length P hp]; omega
    have h3 := List.getElem_of_eq h h1
    rw [List.getElem_take, List.getElem_take] at h3
    have h4 := congrArg Fin.val h3
    rwa [fieldBits_getElem P hp, fieldBits_getElem P hp] at h4
  · intro h
    apply List.ext_getElem
    · simp only [List.length_take, fieldBits_length P hp]
    · intro j h1 h2
      rw [List.getElem_take, List.getElem_take]
      apply Fin.ext
      rw [fieldBits_getElem P hp, fieldBits_getElem P hp]
      have hj : j < r := by simp only [List.length_take, fieldBits_length P hp] at h1; omega
      exact h ⟨j, by omega⟩ hj

lemma project_eq_iff_mem (r : ℕ) (hr : r ≤ P.k) (u u' : F) :
    project P r u = project P r u' ↔ u - u' ∈ grayKernel P r := by
  rw [grayKernel_iff P hp r hr, project_eq_iff P hp r hr]
  simp only [coord_sub_eq_zero P hp]

lemma good2_len (m L r : ℕ) (Γ : Competitors) (hΓ : ValidCompetitors m L Γ) (hr : r ≤ P.k)
    (hLr : 2 * L ≤ 2 ^ r) (x : Word) (hx : x.length = m) (a : F)
    (ha : ∀ x' ∈ Γ x, (payloadPolynomial P m x).eval a ≠ (payloadPolynomial P m x').eval a) :
    2 ^ (P.k - 1) ≤ (goodSecond P m r Γ x a).length := by
  classical
  obtain ⟨pb, hG, hpb⟩ := goodSecond_eq P m r Γ x a
  rw [hG]
  have hge := card_filter_ge P hp pb
    ((Γ x).biUnion (fun x' => (grayKernel P r).toFinset.image
      (fun z => ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a)⁻¹ * z)))
    (by
      intro lam hlam
      rw [hpb]
      intro x' hx' he
      apply hlam
      rw [Finset.mem_biUnion]
      refine ⟨x', hx', ?_⟩
      rw [Finset.mem_image]
      have hδ := sub_ne_zero.mpr (ha x' hx')
      refine ⟨lam * ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a), ?_, ?_⟩
      · rw [List.mem_toFinset, mul_sub, ← project_eq_iff_mem P hp r hr]
        exact he
      · rw [mul_comm lam, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul])
  have hcard : ((Γ x).biUnion (fun x' => (grayKernel P r).toFinset.image
      (fun z => ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a)⁻¹ * z))).card
      ≤ L * 2 ^ (P.k - r) := by
    calc _ ≤ ∑ x' ∈ Γ x, ((grayKernel P r).toFinset.image
          (fun z => ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a)⁻¹ * z)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x' ∈ Γ x, 2 ^ (P.k - r) := by
          apply Finset.sum_le_sum
          intro x' _
          exact Finset.card_image_le.trans
            ((List.toFinset_card_le _).trans (grayKernel_length P r).le)
      _ = (Γ x).card * 2 ^ (P.k - r) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * 2 ^ (P.k - r) := Nat.mul_le_mul_right _ (hΓ.2.2 x hx).1
  have hk := P.positiveDegree
  have h2k : 2 ^ P.k = 2 * 2 ^ (P.k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2r : 2 ^ r * 2 ^ (P.k - r) = 2 ^ P.k := by
    rw [← pow_add]; congr 1; omega
  have h4 : 2 * L * 2 ^ (P.k - r) ≤ 2 ^ r * 2 ^ (P.k - r) := Nat.mul_le_mul_right _ hLr
  have h5 : 2 * L * 2 ^ (P.k - r) = 2 * (L * 2 ^ (P.k - r)) := by ring
  omega

end gray

section raw

variable {F : Type} [Field F] [Fintype F] (P : FieldPresentation F) (hp : P.p = 2)
include hp

open Polynomial

lemma rawBadFirst_mem (m L : ℕ) (Γ : Competitors) (hΓ : ValidCompetitors m L Γ) (x : Word)
    (hx : x.length = m) (y : F) :
    y ∈ rawBadFirst P m x (Γ x).toList ↔
      ∃ x' ∈ Γ x, (payloadPolynomial P m x).eval y = (payloadPolynomial P m x').eval y := by
  unfold rawBadFirst
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x', hx', hy⟩
    rw [Finset.mem_toList] at hx'
    refine ⟨x', hx', ?_⟩
    rw [procC1_spec P hp _ (payload_sub_ne P hp m L Γ hΓ x hx x' hx'), IsRoot.def, eval_sub,
      sub_eq_zero] at hy
    exact hy
  · rintro ⟨x', hx', hy⟩
    refine ⟨x', Finset.mem_toList.mpr hx', ?_⟩
    rw [procC1_spec P hp _ (payload_sub_ne P hp m L Γ hΓ x hx x' hx'), IsRoot.def, eval_sub,
      sub_eq_zero]
    exact hy

lemma rawBadSecond_mem (m r : ℕ) (hr : r ≤ P.k) (Γ : Competitors) (x : Word) (a : F)
    (ha : ∀ x' ∈ Γ x, (payloadPolynomial P m x).eval a ≠ (payloadPolynomial P m x').eval a)
    (y : F) :
    y ∈ rawBadSecond P m r x a (Γ x).toList ↔
      ∃ x' ∈ Γ x, project P r (y * (payloadPolynomial P m x).eval a) =
        project P r (y * (payloadPolynomial P m x').eval a) := by
  unfold rawBadSecond
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨x', hx', z, hz, rfl⟩
    refine ⟨x', hx', ?_⟩
    have hδ := sub_ne_zero.mpr (ha x' hx')
    rw [project_eq_iff_mem P hp r hr]
    have e : ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a)⁻¹ * z *
        (payloadPolynomial P m x).eval a -
        ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a)⁻¹ * z *
        (payloadPolynomial P m x').eval a =
        z * (((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a)⁻¹ *
          ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a)) := by ring
    rw [e, inv_mul_cancel₀ hδ, mul_one]
    exact hz
  · rintro ⟨x', hx', he⟩
    have hδ := sub_ne_zero.mpr (ha x' hx')
    refine ⟨x', hx', y * ((payloadPolynomial P m x).eval a - (payloadPolynomial P m x').eval a),
      ?_, ?_⟩
    · rw [project_eq_iff_mem P hp r hr, ← mul_sub] at he
      exact he
    · rw [mul_comm y, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]

end raw

section assembly

variable {F : Type} [Field F] [Fintype F] (P : FieldPresentation F) (hp : P.p = 2)
include hp

lemma fieldBits_inj {a b : F} (h : fieldBits P a = fieldBits P b) : a = b := by
  rw [← fromBits_fieldBits P hp a, ← fromBits_fieldBits P hp b, h]

omit hp in
lemma tag_form (m r : ℕ) (Γ : Competitors) (x sigma tau : Word) :
    ∃ a lam : F, tag P m r Γ x sigma tau =
      fieldBits P a ++ fieldBits P lam ++ project P r (lam * (payloadPolynomial P m x).eval a) :=
  ⟨_, _, rfl⟩

lemma tag_spec (m L r : ℕ) (Γ : Competitors) (hΓ : ValidCompetitors m L Γ)
    (hpar : ValidParameters m L P.k r) (x sigma tau : Word) (hx : x.length = m)
    (hs : sigma.length = P.k - 1) (ht : tau.length = P.k - 1) :
    ∃ a lam : F, tag P m r Γ x sigma tau =
        fieldBits P a ++ fieldBits P lam ++ project P r (lam * (payloadPolynomial P m x).eval a) ∧
      (∀ x' ∈ Γ x, project P r (lam * (payloadPolynomial P m x).eval a) ≠
        project P r (lam * (payloadPolynomial P m x').eval a)) ∧
      (rankIndex ((badFirst P m x (Γ x).toList).map (fieldIndex P)) (fieldIndex P a)).1 =
        some (value sigma + 1) ∧
      (rankIndex ((badSecond P m r x a (Γ x).toList).map (fieldIndex P)) (fieldIndex P lam)).1 =
        some (value tau + 1) := by
  obtain ⟨_, hr, hbc, hLr⟩ := hpar
  obtain ⟨pb1, hG1, hpb1⟩ := goodFirst_eq P m Γ x
  have hlen1 := good1_len P hp m L Γ hΓ hbc x hx
  have hvs : value sigma < (goodFirst P m Γ x).length :=
    lt_of_lt_of_le (by have := value_lt sigma; rwa [hs] at this) hlen1
  have hraw1 : ∀ y, y ∈ rawBadFirst P m x (Γ x).toList ↔ pb1 y = false := by
    intro y
    rw [rawBadFirst_mem P hp m L Γ hΓ x hx, ← Bool.not_eq_true, hpb1]
    constructor
    · rintro ⟨x', hx', he⟩ h; exact h x' hx' he
    · intro h; by_contra hne; push_neg at hne; exact h hne
  have hmemG1 : ∀ y ∈ goodFirst P m Γ x, ∀ x' ∈ Γ x,
      (payloadPolynomial P m x).eval y ≠ (payloadPolynomial P m x').eval y := by
    intro y hy; rw [hG1, List.mem_filter, hpb1] at hy; exact hy.2
  have hrank1 := rank_spec P hp pb1 _ hraw1 _ hG1 _ hvs
  have hagood := hmemG1 _ (List.getElem_mem hvs)
  set a := (goodFirst P m Γ x)[value sigma] with ha_def
  have hA : ((goodFirst P m Γ x)[value sigma]?).getD 0 = a := by
    rw [List.getElem?_eq_getElem hvs, Option.getD_some]
  obtain ⟨pb2, hG2, hpb2⟩ := goodSecond_eq P m r Γ x a
  have hlen2 := good2_len P hp m L r Γ hΓ hr hLr x hx a hagood
  have hvt : value tau < (goodSecond P m r Γ x a).length :=
    lt_of_lt_of_le (by have := value_lt tau; rwa [ht] at this) hlen2
  have hraw2 : ∀ y, y ∈ rawBadSecond P m r x a (Γ x).toList ↔ pb2 y = false := by
    intro y
    rw [rawBadSecond_mem P hp m r hr Γ x a hagood, ← Bool.not_eq_true, hpb2]
    constructor
    · rintro ⟨x', hx', he⟩ h; exact h x' hx' he
    · intro h; by_contra hne; push_neg at hne; exact h hne
  have hmemG2 : ∀ y ∈ goodSecond P m r Γ x a, ∀ x' ∈ Γ x,
      project P r (y * (payloadPolynomial P m x).eval a) ≠
        project P r (y * (payloadPolynomial P m x').eval a) := by
    intro y hy; rw [hG2, List.mem_filter, hpb2] at hy; exact hy.2
  have hrank2 := rank_spec P hp pb2 _ hraw2 _ hG2 _ hvt
  have hlamgood := hmemG2 _ (List.getElem_mem hvt)
  set lam := (goodSecond P m r Γ x a)[value tau] with hlam_def
  have hB : ((goodSecond P m r Γ x a)[value tau]?).getD 0 = lam := by
    rw [List.getElem?_eq_getElem hvt, Option.getD_some]
  refine ⟨a, lam, ?_, hlamgood, hrank1, hrank2⟩
  simp only [tag, hA, hB]

omit hp in
lemma rankRecovery_result (m r : ℕ) (Γ : Competitors) (x T : Word)
    (hT : T.length = 2 * P.k + r) (v w : ℕ)
    (h1 : (rankIndex ((badFirst P m x (Γ x).toList).map (fieldIndex P))
      (fieldIndex P (fromBits P (T.take P.k)))).1 = some v)
    (hv : ¬(v = 0 ∨ 2 ^ (P.k - 1) < v))
    (h2 : (rankIndex ((badSecond P m r x (fromBits P (T.take P.k)) (Γ x).toList).map
      (fieldIndex P)) (fieldIndex P (fromBits P ((T.drop P.k).take P.k)))).1 = some w)
    (hw : ¬(w = 0 ∨ 2 ^ (P.k - 1) < w)) :
    recoverRanks P m r Γ x T = some (binary (P.k - 1) (v - 1), binary (P.k - 1) (w - 1)) := by
  unfold recoverRanks rankRecovery
  simp only [hT, ne_eq, not_true_eq_false, ↓reduceIte, h1, hv, h2, hw]

lemma recover_eq (m L r : ℕ) (Γ : Competitors) (hΓ : ValidCompetitors m L Γ)
    (hpar : ValidParameters m L P.k r) (x sigma tau : Word) (hx : x.length = m)
    (hs : sigma.length = P.k - 1) (ht : tau.length = P.k - 1) :
    recoverRanks P m r Γ x (tag P m r Γ x sigma tau) = some (sigma, tau) := by
  obtain ⟨a, lam, hT, _, hr1, hr2⟩ := tag_spec P hp m L r Γ hΓ hpar x sigma tau hx hs ht
  have hr : r ≤ P.k := hpar.2.1
  have hlenA := fieldBits_length P hp a
  have hlenL := fieldBits_length P hp lam
  have htake : (fieldBits P a ++ fieldBits P lam ++
      project P r (lam * (payloadPolynomial P m x).eval a)).take P.k = fieldBits P a := by
    rw [List.append_assoc, List.take_left' hlenA]
  have hdrop : ((fieldBits P a ++ fieldBits P lam ++
      project P r (lam * (payloadPolynomial P m x).eval a)).drop P.k).take P.k =
      fieldBits P lam := by
    rw [List.append_assoc, List.drop_left' hlenA, List.take_left' hlenL]
  have hlen : (fieldBits P a ++ fieldBits P lam ++
      project P r (lam * (payloadPolynomial P m x).eval a)).length = 2 * P.k + r := by
    simp only [List.length_append, hlenA, hlenL, project, List.length_take,
      fieldBits_length P hp]
    omega
  have hvs := value_lt sigma
  have hvt := value_lt tau
  rw [hs] at hvs
  rw [ht] at hvt
  rw [hT, rankRecovery_result P m r Γ x _ hlen (value sigma + 1) (value tau + 1)
    (by rw [htake, fromBits_fieldBits P hp]; exact hr1) (by omega)
    (by rw [htake, hdrop, fromBits_fieldBits P hp, fromBits_fieldBits P hp]; exact hr2)
    (by omega)]
  have e1 : binary (P.k - 1) (value sigma) = sigma := by rw [← hs, binary_value]
  have e2 : binary (P.k - 1) (value tau) = tau := by rw [← ht, binary_value]
  simp only [Nat.add_sub_cancel, e1, e2]

omit hp in
lemma part6 (L r : ℕ) (hL : 1 ≤ L) (hr : r = EditMulticoloring.Code.ceilLog 2 (2 * L)) :
    (r + 2 : ℝ) < log₂ L + 4 := by
  have h4 : 2 ^ r < 4 * L := by
    unfold EditMulticoloring.Code.ceilLog EditMulticoloring.Code.floorLog at hr
    dsimp only at hr
    have hpow := Nat.pow_log_le_self 2 (show 2 * L ≠ 0 by omega)
    split_ifs at hr with hle
    · subst hr; omega
    · subst hr
      rw [pow_succ]
      omega
  have h4' : (2 : ℝ) ^ r < 4 * L := by exact_mod_cast h4
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : Real.log ((2 : ℝ) ^ r) < Real.log (4 * L) := Real.log_lt_log (by positivity) h4'
  rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hL'),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h5
  push_cast at h5
  have h6 : (r : ℝ) - 2 < Real.log L / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]; linarith
  unfold log₂
  linarith

end assembly

theorem main_thm {F : Type} [Field F] [Fintype F]
    (P : FieldPresentation F) (hp : P.p = 2) (m L r : ℕ) (Γ : Competitors)
    (hΓ : ValidCompetitors m L Γ) (hpar : ValidParameters m L P.k r) :
    (∀ x sigma tau : Word, x.length = m → sigma.length = P.k - 1 →
      tau.length = P.k - 1 → (tag P m r Γ x sigma tau).length = 2 * P.k + r) ∧
    (∀ x x' sigma tau sigma' tau' : Word,
      x.length = m → x' ∈ Γ x → sigma.length = P.k - 1 → tau.length = P.k - 1 →
      sigma'.length = P.k - 1 → tau'.length = P.k - 1 →
      tag P m r Γ x sigma tau ≠ tag P m r Γ x' sigma' tau') ∧
    (∀ x sigma tau : Word, x.length = m → sigma.length = P.k - 1 →
      tau.length = P.k - 1 →
      recoverRanks P m r Γ x (tag P m r Γ x sigma tau) = some (sigma, tau)) ∧
    (∀ x sigma tau sigma' tau' : Word,
      x.length = m → sigma.length = P.k - 1 → tau.length = P.k - 1 →
      sigma'.length = P.k - 1 → tau'.length = P.k - 1 →
      tag P m r Γ x sigma tau = tag P m r Γ x sigma' tau' → sigma = sigma' ∧ tau = tau') ∧
    ((2 * P.k + r : ℕ) : ℤ) - (2 * (P.k - 1) : ℕ) = (r + 2 : ℕ) ∧
    (r = EditMulticoloring.Code.ceilLog 2 (2 * L) → (r + 2 : ℝ) < log₂ L + 4) := by
  have hr : r ≤ P.k := hpar.2.1
  have hk := P.positiveDegree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x sigma tau _ _ _
    obtain ⟨a, lam, hT⟩ := tag_form P m r Γ x sigma tau
    rw [hT]
    simp only [List.length_append, fieldBits_length P hp, project, List.length_take]
    omega
  · intro x x' sigma tau sigma' tau' hx hx' hs ht _ _ heq
    obtain ⟨a, lam, hT, hlamgood, _, _⟩ := tag_spec P hp m L r Γ hΓ hpar x sigma tau hx hs ht
    obtain ⟨a', lam', hT'⟩ := tag_form P m r Γ x' sigma' tau'
    rw [hT, hT'] at heq
    have hl : (fieldBits P a ++ fieldBits P lam).length =
        (fieldBits P a' ++ fieldBits P lam').length := by
      simp only [List.length_append, fieldBits_length P hp]
    obtain ⟨h12, h3⟩ := List.append_inj heq hl
    obtain ⟨h1, h2⟩ := List.append_inj h12 (by rw [fieldBits_length P hp, fieldBits_length P hp])
    have ha := fieldBits_inj P hp h1
    have hl' := fieldBits_inj P hp h2
    subst ha hl'
    exact hlamgood x' hx' h3
  · intro x sigma tau hx hs ht
    exact recover_eq P hp m L r Γ hΓ hpar x sigma tau hx hs ht
  · intro x sigma tau sigma' tau' hx hs ht hs' ht' heq
    have h1 := recover_eq P hp m L r Γ hΓ hpar x sigma tau hx hs ht
    have h2 := recover_eq P hp m L r Γ hΓ hpar x sigma' tau' hx hs' ht'
    rw [heq, h2] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  · omega
  · intro hrdef
    exact part6 L r hΓ.2.1 hrdef

end P2M_d06f55b1

theorem solution {F : Type} [Field F] [Fintype F]
    (P : FieldPresentation F) (hp : P.p = 2) (m L r : ℕ) (Γ : Competitors)
    (hΓ : ValidCompetitors m L Γ) (hpar : ValidParameters m L P.k r) :
    (∀ x sigma tau : Word, x.length = m → sigma.length = P.k - 1 →
      tau.length = P.k - 1 → (tag P m r Γ x sigma tau).length = 2 * P.k + r) ∧
    (∀ x x' sigma tau sigma' tau' : Word,
      x.length = m → x' ∈ Γ x → sigma.length = P.k - 1 → tau.length = P.k - 1 →
      sigma'.length = P.k - 1 → tau'.length = P.k - 1 →
      tag P m r Γ x sigma tau ≠ tag P m r Γ x' sigma' tau') ∧
    (∀ x sigma tau : Word, x.length = m → sigma.length = P.k - 1 →
      tau.length = P.k - 1 →
      recoverRanks P m r Γ x (tag P m r Γ x sigma tau) = some (sigma, tau)) ∧
    (∀ x sigma tau sigma' tau' : Word,
      x.length = m → sigma.length = P.k - 1 → tau.length = P.k - 1 →
      sigma'.length = P.k - 1 → tau'.length = P.k - 1 →
      tag P m r Γ x sigma tau = tag P m r Γ x sigma' tau' → sigma = sigma' ∧ tau = tau') ∧
    ((2 * P.k + r : ℕ) : ℤ) - (2 * (P.k - 1) : ℕ) = (r + 2 : ℕ) ∧
    (r = EditMulticoloring.Code.ceilLog 2 (2 * L) → (r + 2 : ℝ) < log₂ L + 4)
    := P2M_d06f55b1.main_thm P hp m L r Γ hΓ hpar
