-- Prove2me | solution 1 for QCEquivAnd.example_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T11:15:16.073921+00:00
-- url     : https://prove2.me/submissions/1659f823-d119-4f71-973f-93fba4ef1977

import Mathlib
import Definitions.hex_f0.hex_85.Def_QCEquivAnd_Gates

open QCEquivAnd Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma qce_sign {S T : Finset ι} (h : T ⊆ S) :
    (-1 : ℝ) ^ (S.card - T.card) = (-1) ^ S.card * (-1) ^ T.card := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.card_le_card h)
  rw [hc, Nat.add_sub_cancel_left, pow_add]
  have : ((-1 : ℝ) ^ T.card) * (-1) ^ T.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-(-1 : ℝ) ^ c) * this

omit [Fintype ι] in
lemma qce_alt (X : Finset ι) : ∑ U ∈ X.powerset, (-1 : ℝ) ^ U.card = if X = ∅ then 1 else 0 := by
  have := Finset.sum_powerset_neg_one_pow_card (x := X)
  exact_mod_cast this

omit [Fintype ι] in
/-- The sum over the interval `[T, X]` of `(-1)^|S|`. -/
lemma qce_interval (T X : Finset ι) (hT : T ⊆ X) :
    ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ S.card =
      (-1) ^ T.card * if X \ T = ∅ then 1 else 0 := by
  have himg : X.powerset.filter (fun S => T ⊆ S) = (X \ T).powerset.image (fun U => T ∪ U) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hSX, hTS⟩
      refine ⟨S \ T, sdiff_subset_sdiff hSX le_rfl, ?_⟩
      exact union_sdiff_of_subset hTS
    · rintro ⟨U, hU, rfl⟩
      exact ⟨union_subset hT (hU.trans sdiff_subset), subset_union_left⟩
  rw [himg, sum_image, ← qce_alt, mul_sum]
  · refine sum_congr rfl fun U hU => ?_
    rw [mem_powerset] at hU
    rw [card_union_of_disjoint (disjoint_of_subset_right hU disjoint_sdiff), pow_add]
  · intro U hU V hV hUV
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hU hV
    have hU' : Disjoint T U := disjoint_of_subset_right hU disjoint_sdiff
    have hV' : Disjoint T V := disjoint_of_subset_right hV disjoint_sdiff
    have h1 := congrArg (· \ T) hUV
    simp only at h1
    rwa [union_sdiff_cancel_left hU', union_sdiff_cancel_left hV'] at h1

lemma qce_prod_bit (S : Finset ι) (x : Cube ι) :
    ∏ i ∈ S, bit (x i) = if S ⊆ univ.filter (fun i => x i = true) then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => by
      have := h hi; simp only [mem_filter, mem_univ, true_and] at this; simp [bit, this]
  · rw [not_subset] at h
    obtain ⟨i, hi, hx⟩ := h
    exact prod_eq_zero hi (by simp only [mem_filter, mem_univ, true_and] at hx; simp [bit, hx])

lemma qce_indicator (x : Cube ι) : indicator (univ.filter fun i => x i = true) = x := by
  funext i; simp [indicator]

/-- Möbius inversion: the multilinear representation evaluates back to the function. -/
lemma qce_eval_toPoly (h : Cube ι → ℝ) (x : Cube ι) : (toPoly h).eval x = h x := by
  set X := univ.filter fun i => x i = true with hX
  have h1 : (toPoly h).eval x = ∑ S ∈ X.powerset, toPoly h S := by
    simp only [MLPoly.eval, qce_prod_bit, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext S; simp [hX]
  rw [h1]
  simp only [toPoly]
  have h2 : ∀ S ∈ X.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * h (indicator T) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ S.card * ((-1) ^ T.card * h (indicator T)) := by
    intro S _
    refine sum_congr rfl fun T hT => ?_
    rw [qce_sign (mem_powerset.1 hT)]; ring
  rw [sum_congr rfl h2]
  rw [sum_comm' (t' := X.powerset) (s' := fun T => X.powerset.filter fun S => T ⊆ S)]
  · have h3 : ∀ T ∈ X.powerset, ∑ S ∈ X.powerset.filter (fun S => T ⊆ S),
        (-1 : ℝ) ^ S.card * ((-1) ^ T.card * h (indicator T)) =
        if T = X then h (indicator T) else 0 := by
      intro T hT
      rw [← sum_mul, qce_interval T X (mem_powerset.1 hT)]
      have hsq : ((-1 : ℝ) ^ T.card) * (-1) ^ T.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      by_cases hTX : T = X
      · rw [hTX] at hsq ⊢
        rw [if_pos rfl, sdiff_self, bot_eq_empty, if_pos rfl, mul_one]
        linear_combination h (indicator X) * hsq
      · have : X \ T ≠ ∅ := by
          intro he
          exact hTX (Subset.antisymm (mem_powerset.1 hT) (sdiff_eq_empty_iff_subset.1 he))
        simp [this, hTX]
    rw [sum_congr rfl h3, sum_ite_eq' X.powerset X, if_pos (mem_powerset.2 le_rfl), hX,
      qce_indicator]
  · intro S T
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hS, hT⟩; exact ⟨⟨hS, hT⟩, hT.trans hS⟩
    · rintro ⟨⟨hS, hT⟩, _⟩; exact ⟨hS, hT⟩


lemma qce_filter_indicator (T : Finset ι) : univ.filter (fun i => indicator T i = true) = T := by
  ext i; simp [indicator]

/-- Uniqueness of the multilinear representation: `P(Q) = Q`. -/
lemma qce_toPoly_eval (Q : MLPoly ι) : toPoly Q.eval = Q := by
  funext S
  simp only [toPoly, MLPoly.eval, qce_prod_bit, qce_filter_indicator, mul_ite, mul_one, mul_zero]
  have h1 : ∀ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      ∑ U : Finset ι, (if U ⊆ T then Q U else 0) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ S.card * ((-1) ^ T.card * Q U) := by
    intro T hT
    rw [qce_sign (mem_powerset.1 hT), ← sum_filter, mul_sum]
    refine sum_congr (by ext U; simp) fun U _ => by ring
  rw [sum_congr rfl h1]
  rw [sum_comm' (t' := S.powerset) (s' := fun U => S.powerset.filter fun T => U ⊆ T)]
  · have h3 : ∀ U ∈ S.powerset, ∑ T ∈ S.powerset.filter (fun T => U ⊆ T),
        (-1 : ℝ) ^ S.card * ((-1) ^ T.card * Q U) = if U = S then Q U else 0 := by
      intro U hU
      have e1 : ∀ T ∈ S.powerset.filter (fun T => U ⊆ T),
          (-1 : ℝ) ^ S.card * ((-1) ^ T.card * Q U) = (-1) ^ T.card * ((-1) ^ S.card * Q U) := by
        intro T _; ring
      rw [sum_congr rfl e1, ← sum_mul, qce_interval U S (mem_powerset.1 hU)]
      have hsq : ((-1 : ℝ) ^ S.card) * (-1) ^ S.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      by_cases hUS : U = S
      · subst hUS
        rw [if_pos rfl, sdiff_self, bot_eq_empty, if_pos rfl, mul_one]
        linear_combination Q U * hsq
      · have : S \ U ≠ ∅ := by
          intro he
          exact hUS (Subset.antisymm (mem_powerset.1 hU) (sdiff_eq_empty_iff_subset.1 he))
        simp [this, hUS]
    rw [sum_congr rfl h3, sum_ite_eq' S.powerset S, if_pos (mem_powerset.2 le_rfl)]
  · intro T U
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hT, hU⟩; exact ⟨⟨hT, hU⟩, hU.trans hT⟩
    · rintro ⟨⟨hT, hU⟩, _⟩; exact ⟨hT, hU⟩

lemma qce_prod_bit_all {κ : Type} [Fintype κ] (b : κ → Bool) :
    ∏ i, bit (b i) = bit (decide (∀ i, b i = true)) := by
  by_cases h : ∀ i, b i = true
  · simp [bit, h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [bit, hi])]
    simp [bit]; exact ⟨i, by simpa using hi⟩

/-! ### Example 3.6 -/

/-- the per-pair coefficient: `x + y - x y` -/
def aoC : Bool × Bool → ℝ
  | (false, false) => 0
  | (true, false) => 1
  | (false, true) => 1
  | (true, true) => -1

def aoEnc {n : ℕ} (g : Fin n → Bool × Bool) : Finset (Fin n ⊕ Fin n) :=
  univ.filter fun j => Sum.elim (fun i => (g i).1) (fun i => (g i).2) j

def aoDec {n : ℕ} (S : Finset (Fin n ⊕ Fin n)) : Fin n → Bool × Bool :=
  fun i => (decide (Sum.inl i ∈ S), decide (Sum.inr i ∈ S))

def aoEquiv (n : ℕ) : (Fin n → Bool × Bool) ≃ Finset (Fin n ⊕ Fin n) where
  toFun := aoEnc
  invFun := aoDec
  left_inv g := by
    funext i
    simp [aoEnc, aoDec]
  right_inv S := by
    ext j
    unfold aoEnc aoDec
    rw [Finset.mem_filter]
    cases j <;> simp

def aoQ (n : ℕ) : MLPoly (Fin n ⊕ Fin n) := fun S => ∏ i, aoC (aoDec S i)

lemma ao_prod_enc {n : ℕ} (g : Fin n → Bool × Bool) (w : Fin n ⊕ Fin n → ℝ) :
    ∏ j ∈ aoEnc g, w j =
      ∏ i, ((if (g i).1 then w (Sum.inl i) else 1) * (if (g i).2 then w (Sum.inr i) else 1)) := by
  rw [aoEnc, prod_filter, Fintype.prod_sum_type, ← prod_mul_distrib]
  rfl

lemma ao_eval (n : ℕ) (x : Cube (Fin n ⊕ Fin n)) : (aoQ n).eval x = boolFn (andOrFn n) x := by
  unfold MLPoly.eval
  rw [← (aoEquiv n).sum_comp]
  have h1 : ∀ g : Fin n → Bool × Bool, aoQ n (aoEquiv n g) * ∏ j ∈ aoEquiv n g, bit (x j) =
      ∏ i, (aoC (g i) * ((if (g i).1 then bit (x (Sum.inl i)) else 1) *
        (if (g i).2 then bit (x (Sum.inr i)) else 1))) := by
    intro g
    rw [prod_mul_distrib]
    congr 1
    · simp only [aoQ]
      exact prod_congr rfl fun i _ => by rw [show aoDec (aoEquiv n g) = g from (aoEquiv n).left_inv g]
    · exact ao_prod_enc g _
  simp only [h1]
  rw [← Fintype.prod_sum (fun i (b : Bool × Bool) => aoC b * ((if b.1 then bit (x (Sum.inl i)) else 1) *
        (if b.2 then bit (x (Sum.inr i)) else 1)))]
  have h2 : ∀ i : Fin n, ∑ b : Bool × Bool, aoC b * ((if b.1 then bit (x (Sum.inl i)) else 1) *
        (if b.2 then bit (x (Sum.inr i)) else 1)) = bit (x (Sum.inl i) || x (Sum.inr i)) := by
    intro i
    rw [Fintype.sum_prod_type]
    simp only [Fintype.univ_bool, sum_insert (by simp : true ∉ ({false} : Finset Bool)), sum_singleton]
    cases x (Sum.inl i) <;> cases x (Sum.inr i) <;> simp [aoC, bit]
  simp only [h2, qce_prod_bit_all]
  simp [boolFn, andOrFn]

lemma aoC_ne (b : Bool × Bool) : aoC b ≠ 0 ↔ b ≠ (false, false) := by
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [aoC]

lemma ao_toPoly (n : ℕ) : toPoly (boolFn (andOrFn n)) = aoQ n := by
  have : boolFn (andOrFn n) = (aoQ n).eval := funext fun x => (ao_eval n x).symm
  rw [this, qce_toPoly_eval]

lemma ao_spar (n : ℕ) : spar (andOrFn n) = 3 ^ n := by
  unfold spar MLPoly.spar MLPoly.support
  rw [ao_toPoly]
  have : (univ : Finset (Finset (Fin n ⊕ Fin n))).filter (fun S => aoQ n S ≠ 0) =
      (Fintype.piFinset fun _ : Fin n => (univ : Finset (Bool × Bool)).erase (false, false)).map
        (aoEquiv n).toEmbedding := by
    ext S
    rw [mem_map_equiv, mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and, mem_erase, and_true, aoQ]
    rw [prod_ne_zero_iff]
    simp only [mem_univ, true_imp_iff, aoC_ne]
    rfl
  rw [this, card_map, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    card_erase_of_mem (mem_univ _), card_univ]
  rfl

lemma ao_leaf_inj (n : ℕ) : Function.Injective (andOrLeaf (n := n)) := by
  intro A B h
  ext i
  have := congrFun h (Sum.inl i)
  simp only [andOrLeaf] at this
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

lemma ao_prod_bit_on {κ : Type} (A : Finset κ) (b : κ → Bool) :
    ∏ i ∈ A, bit (b i) = bit (decide (∀ i ∈ A, b i = true)) := by
  by_cases h : ∀ i ∈ A, b i = true
  · rw [prod_eq_one fun i hi => by simp [bit, h i hi]]
    simp only [bit]
    rw [if_pos (by simpa using h)]
  · push Not at h
    obtain ⟨i, hiA, hi⟩ := h
    rw [prod_eq_zero hiA (by simp [bit, hi])]
    simp only [bit]
    rw [if_neg]; simp only [decide_eq_true_eq, not_forall]; exact ⟨i, hiA, by simpa using hi⟩

/-- the monomial `∏_{j ∈ M} x_j` -/
def aoMono {κ : Type} [DecidableEq κ] (M : Finset κ) : MLPoly κ := fun S => if S = M then 1 else 0

lemma ao_mono_eval {κ : Type} [Fintype κ] [DecidableEq κ] (M : Finset κ) (x : Cube κ) :
    (aoMono M).eval x = ∏ j ∈ M, bit (x j) := by
  simp [MLPoly.eval, aoMono]

lemma ao_mono_deg {κ : Type} [Fintype κ] [DecidableEq κ] (M : Finset κ) : (aoMono M).deg = M.card := by
  unfold MLPoly.deg MLPoly.support
  have : (univ : Finset (Finset κ)).filter (fun S => aoMono M S ≠ 0) = {M} := by
    ext S; simp [aoMono]
  rw [this, sup_singleton]

lemma ao_leaf_restrict (n : ℕ) (A : Finset (Fin n)) :
    restrictFn (andOrLeaf A) (toPoly (boolFn (andOrFn n))).eval =
      (aoMono (A.image Sum.inl)).eval := by
  funext x
  rw [restrictFn, qce_eval_toPoly, ao_mono_eval, prod_image (fun a _ b _ h => Sum.inl_injective h),
    ao_prod_bit_on]
  simp only [boolFn, andOrFn]
  congr 2
  apply propext
  constructor
  · intro h i hi
    have := h i
    simpa [Restriction.fill, andOrLeaf, hi] using this
  · intro h i
    by_cases hi : i ∈ A
    · simp [Restriction.fill, andOrLeaf, hi, h i hi]
    · simp [Restriction.fill, andOrLeaf, hi]

lemma ao_leaf_free (n : ℕ) (A : Finset (Fin n)) : (andOrLeaf A).free = A.image Sum.inl := by
  ext j
  cases j with
  | inl i =>
    rw [Restriction.free, Finset.mem_filter]
    by_cases hi : i ∈ A <;> simp [andOrLeaf, hi]
  | inr i =>
    rw [Restriction.free, Finset.mem_filter]
    by_cases hi : i ∈ A <;> simp [andOrLeaf, hi]

theorem ao_example_3_6 (n : ℕ) :
    spar (andOrFn n) = 3 ^ n ∧ IsSemiAdaptiveTree n (andOrTree n) ∧
      coreVars (andOrTree n) = Finset.univ.image Sum.inl ∧
      IsMaxDegTree (toPoly (boolFn (andOrFn n))) (andOrTree n) := by
  refine ⟨ao_spar n, ?_, ?_, ?_⟩
  · refine ⟨?_, univ.image Sum.inl, ?_, ?_, ?_⟩
    · rw [andOrTree, card_image_of_injective _ (ao_leaf_inj n), card_univ, Fintype.card_finset,
        Fintype.card_fin]
    · rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
    · intro ρ hρ j hj
      obtain ⟨A, -, rfl⟩ := mem_image.1 hρ
      cases j with
      | inl i => exact absurd (mem_image.2 ⟨i, mem_univ _, rfl⟩) hj
      | inr i => by_cases hi : i ∈ A <;> simp [andOrLeaf, hi]
    · intro A' _
      refine ⟨andOrLeaf (univ.filter fun i => Sum.inl i ∈ A'), ⟨mem_image.2 ⟨_, mem_univ _, rfl⟩, ?_⟩, ?_⟩
      · intro j hj
        obtain ⟨i, -, rfl⟩ := mem_image.1 hj
        simp [andOrLeaf, starAssign]
      · rintro ρ ⟨hρ, hag⟩
        obtain ⟨C, -, rfl⟩ := mem_image.1 hρ
        congr 1
        ext i
        have := hag (Sum.inl i) (mem_image.2 ⟨i, mem_univ _, rfl⟩)
        simp only [andOrLeaf, starAssign] at this
        by_cases h1 : i ∈ C <;> by_cases h2 : Sum.inl i ∈ A' <;> simp_all
  · ext j
    simp only [coreVars, mem_filter, mem_univ, true_and, mem_image]
    cases j with
    | inl i =>
      simp only [Sum.inl.injEq]
      exact ⟨fun _ => ⟨i, rfl⟩, fun _ =>
        ⟨andOrLeaf univ, mem_image.2 ⟨univ, mem_univ _, rfl⟩, by simp [andOrLeaf]⟩⟩
    | inr i =>
      simp only [reduceCtorEq, exists_false, iff_false, not_exists, not_and]
      intro ρ hρ
      obtain ⟨A, -, rfl⟩ := mem_image.1 hρ
      by_cases hi : i ∈ A <;> simp [andOrLeaf, hi]
  · intro ρ hρ
    obtain ⟨A, -, rfl⟩ := mem_image.1 hρ
    unfold IsMaxDegree MLPoly.restrict
    rw [ao_leaf_restrict, qce_toPoly_eval, ao_mono_deg, ao_leaf_free]

theorem solution (n : ℕ) :
    spar (andOrFn n) = 3 ^ n ∧ IsSemiAdaptiveTree n (andOrTree n) ∧
      coreVars (andOrTree n) = Finset.univ.image Sum.inl ∧
      IsMaxDegTree (toPoly (boolFn (andOrFn n))) (andOrTree n) :=
  ao_example_3_6 n
