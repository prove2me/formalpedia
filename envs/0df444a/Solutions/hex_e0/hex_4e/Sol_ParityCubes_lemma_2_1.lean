-- Prove2me | solution 1 for ParityCubes.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:23:10.768883+00:00
-- url     : https://prove2.me/submissions/dad85112-361c-4fb6-9c00-e7ea6e5e499c

import Mathlib
import Definitions.hex_85.hex_99.Def_ParityCubes_cubeSum
import Definitions.hex_a2.hex_1b.Def_ParityCubes_anfCoeff

set_option autoImplicit false

namespace ParityCubes

namespace L21Proof

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Booleans as elements of `𝔽₂`. -/
def Z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem Z_inj {a b : Bool} (h : Z a = Z b) : a = b := by
  cases a <;> cases b <;> simp_all [Z]

theorem Z_decide_odd (n : ℕ) : Z (decide (Odd n)) = (n : ZMod 2) := by
  by_cases h : Odd n
  · simp [Z, h, (ZMod.natCast_eq_one_iff_odd).mpr h]
  · have he : Even n := Nat.not_odd_iff_even.mp h
    simp [Z, h, (ZMod.natCast_eq_zero_iff_even).mpr he]

theorem two_pow_zmod (m : ℕ) : ((2 ^ m : ℕ) : ZMod 2) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, if_false, pow_succ]
    have : (2 : ZMod 2) = 0 := rfl
    simp [this]

omit [Fintype α] in
/-- Möbius inversion over `𝔽₂` on the subset lattice. -/
theorem inv (h : Finset α → ZMod 2) (D : Finset α) :
    ∑ E ∈ D.powerset, ∑ D' ∈ E.powerset, h D' = h D := by
  rw [Finset.sum_comm' (t' := D.powerset) (s' := fun D' => Finset.Icc D' D)]
  · have : ∀ D' ∈ D.powerset, ∑ _E ∈ Finset.Icc D' D, h D' =
        if D' = D then h D else 0 := by
      intro D' hD'
      rw [Finset.sum_const, Finset.card_Icc_finset (Finset.mem_powerset.mp hD'), nsmul_eq_mul,
        two_pow_zmod]
      have hsub := Finset.mem_powerset.mp hD'
      by_cases hDD : D' = D
      · subst hDD; simp
      · have : D.card - D'.card ≠ 0 := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hDD⟩)
          omega
        simp [this, hDD]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' D.powerset D (fun _ => h D)]
    simp
  · intro E D'
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    constructor
    · rintro ⟨hE, hD'⟩; exact ⟨⟨hD', hE⟩, hD'.trans hE⟩
    · rintro ⟨⟨hD', hE⟩, -⟩; exact ⟨hE, hD'⟩


/-- Indicator assignment of a set. -/
def ind (T : Finset α) : α → Bool := fun i => decide (i ∈ T)

/-- ANF coefficient as an element of `𝔽₂`. -/
def cZ (f : (α → Bool) → Bool) (A : Finset α) : ZMod 2 :=
  ∑ B ∈ A.powerset, Z (f (ind B))

theorem Z_anfCoeff (f : (α → Bool) → Bool) (A : Finset α) : Z (anfCoeff f A) = cZ f A := by
  unfold anfCoeff cZ
  rw [Z_decide_odd, Finset.natCast_card_filter]
  rfl

/-- The ANF expansion `f(1_T) = ⨁_{A ⊆ T} c_A`. -/
theorem expand (f : (α → Bool) → Bool) (T : Finset α) :
    Z (f (ind T)) = ∑ A ∈ T.powerset, cZ f A :=
  (inv (fun B => Z (f (ind B))) T).symm

/-- The off-`S` support of `y`. -/
def offS (S : Finset α) (y : α → Bool) : Finset α :=
  Finset.univ.filter (fun i => i ∉ S ∧ y i = true)

theorem cubeSum_eq (f : (α → Bool) → Bool) (S : Finset α) (y : α → Bool) :
    Z (cubeSum f S y) = ∑ U ∈ S.powerset, Z (f (ind (offS S y ∪ U))) := by
  unfold cubeSum
  rw [Z_decide_odd, Finset.natCast_card_filter]
  have h1 : ∀ x : α → Bool,
      (if ((∀ i, i ∉ S → x i = y i) ∧ f x = true) then (1 : ZMod 2) else 0) =
        if (∀ i, i ∉ S → x i = y i) then Z (f x) else 0 := by
    intro x
    by_cases ha : ∀ i, i ∉ S → x i = y i
    · cases hf : f x <;> simp [ha, Z]
    · simp [ha]
  simp only [h1]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => Finset.univ.filter (fun i => x i = true) ∩ S)
    (fun U => ind (offS S y ∪ U)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.inter_subset_right
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_powerset] at hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have hiU : i ∉ U := fun h => hi (hU h)
    simp [ind, offS, hi, hiU]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext i
    by_cases hi : i ∈ S
    · simp [ind, offS, hi]
    · simp [ind, offS, hi, hx i hi]
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_powerset] at hU
    ext i
    by_cases hi : i ∈ S
    · simp [ind, offS, hi]
    · have hiU : i ∉ U := fun h => hi (hU h)
      simp [ind, offS, hi, hiU]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    congr 2
    funext i
    by_cases hi : i ∈ S
    · simp [ind, offS, hi]
    · simp [ind, offS, hi, hx i hi]

omit [Fintype α] in
theorem sdiff_sub (A Y U : Finset α) : A \ Y ⊆ U ↔ A ⊆ Y ∪ U := sdiff_le_iff

theorem count_U (S Y A : Finset α) (hYS : Disjoint Y S) :
    (((S.powerset.filter (fun U => A ⊆ Y ∪ U)).card : ℕ) : ZMod 2) =
      if S ⊆ A ∧ A ⊆ S ∪ Y then 1 else 0 := by
  by_cases hA : A ⊆ S ∪ Y
  · have hAY : A \ Y ⊆ S := by
      rw [sdiff_sub]
      exact hA.trans (by rw [Finset.union_comm])
    have heq : S.powerset.filter (fun U => A ⊆ Y ∪ U) = Finset.Icc (A \ Y) S := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc, sdiff_sub]
      tauto
    rw [heq, Finset.card_Icc_finset hAY, two_pow_zmod]
    have hiff : S.card - (A \ Y).card = 0 ↔ S ⊆ A := by
      constructor
      · intro h
        have hc : S.card ≤ (A \ Y).card := by omega
        have := Finset.eq_of_subset_of_card_le hAY hc
        rw [← this]
        exact Finset.sdiff_subset
      · intro hSA
        have : S ⊆ A \ Y := by
          intro i hi
          rw [Finset.mem_sdiff]
          exact ⟨hSA hi, fun hY => Finset.disjoint_left.mp hYS hY hi⟩
        have := Finset.card_le_card this
        omega
    by_cases hSA : S ⊆ A
    · simp [hiff.mpr hSA, hSA, hA]
    · have : S.card - (A \ Y).card ≠ 0 := fun h => hSA (hiff.mp h)
      simp [this, hSA]
  · have : S.powerset.filter (fun U => A ⊆ Y ∪ U) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro U hU hAU
      apply hA
      intro i hi
      rcases Finset.mem_union.mp (hAU hi) with h | h
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_powerset.mp hU h)
    rw [this]
    simp [hA]

theorem swap_sum (f : (α → Bool) → Bool) (S Y : Finset α) (hYS : Disjoint Y S) :
    ∑ U ∈ S.powerset, ∑ A ∈ (Y ∪ U).powerset, cZ f A =
      ∑ A ∈ Finset.univ.filter (fun A => S ⊆ A ∧ A ⊆ S ∪ Y), cZ f A := by
  have h1 : ∀ U : Finset α, ∑ A ∈ (Y ∪ U).powerset, cZ f A =
      ∑ A : Finset α, if A ⊆ Y ∪ U then cZ f A else 0 := by
    intro U
    rw [← Finset.sum_filter]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count_U S Y A hYS]
  split_ifs <;> simp

theorem offS_disj (S : Finset α) (y : α → Bool) : Disjoint (offS S y) S := by
  rw [Finset.disjoint_left]
  intro i hi
  exact (Finset.mem_filter.mp hi).2.1

theorem part_a (f : (α → Bool) → Bool) (S : Finset α) (y : α → Bool) :
    Z (cubeSum f S y) =
      ∑ A ∈ Finset.univ.filter (fun A => S ⊆ A ∧ A ⊆ S ∪ offS S y), cZ f A := by
  rw [cubeSum_eq]
  simp only [expand]
  exact swap_sum f S (offS S y) (offS_disj S y)

theorem cond_iff (S A : Finset α) (y : α → Bool) :
    (∀ i ∈ A \ S, y i = true) ↔ A ⊆ S ∪ offS S y := by
  constructor
  · intro h i hi
    by_cases hiS : i ∈ S
    · exact Finset.mem_union_left _ hiS
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS, h i (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)⟩)
  · intro h i hi
    obtain ⟨hiA, hiS⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp (h hiA) with h' | h'
    · exact absurd h' hiS
    · exact (Finset.mem_filter.mp h').2.2

theorem lemma_a (f : (α → Bool) → Bool) (S : Finset α) (y : α → Bool) :
    cubeSum f S y = decide (Odd (Finset.univ.filter (fun A : Finset α =>
        S ⊆ A ∧ anfCoeff f A = true ∧ ∀ i ∈ A \ S, y i = true)).card) := by
  apply Z_inj
  rw [part_a, Z_decide_odd, Finset.natCast_card_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  have hc := cond_iff S A y
  have hz := Z_anfCoeff f A
  by_cases h1 : S ⊆ A <;> by_cases h2 : A ⊆ S ∪ offS S y <;>
    cases h3 : anfCoeff f A <;> simp_all [Z]

theorem offS_ind (S E : Finset α) (hES : Disjoint E S) : offS S (ind E) = E := by
  ext i
  simp only [offS, ind, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨fun hS => Finset.disjoint_left.mp hES h hS, h⟩

theorem cube_ind (f : (α → Bool) → Bool) (S E : Finset α) (hES : Disjoint E S) :
    Z (cubeSum f S (ind E)) = ∑ E' ∈ E.powerset, cZ f (S ∪ E') := by
  rw [part_a, offS_ind S E hES]
  symm
  refine Finset.sum_nbij' (fun E' => S ∪ E') (fun A => A \ S) ?_ ?_ ?_ ?_ ?_
  · intro E' hE'
    simp only [Finset.mem_coe, Finset.mem_powerset] at hE'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.subset_union_left, Finset.union_subset_union (le_refl S) hE'⟩
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    simp only [Finset.mem_coe, Finset.mem_powerset]
    rw [sdiff_sub]
    exact hA.2
  · intro E' hE'
    simp only [Finset.mem_coe, Finset.mem_powerset] at hE'
    have hd : Disjoint E' S := Finset.disjoint_of_subset_left hE' hES
    rw [Finset.union_sdiff_left]
    exact Finset.sdiff_eq_self_of_disjoint hd
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact Finset.union_sdiff_of_subset hA.1
  · intro E' _
    rfl

theorem coeff_inv (f : (α → Bool) → Bool) (S D : Finset α) (hDS : Disjoint D S) :
    cZ f (S ∪ D) = ∑ E ∈ D.powerset, Z (cubeSum f S (ind E)) := by
  have : ∀ E ∈ D.powerset, Z (cubeSum f S (ind E)) = ∑ E' ∈ E.powerset, cZ f (S ∪ E') := by
    intro E hE
    exact cube_ind f S E (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hE) hDS)
  rw [Finset.sum_congr rfl this]
  exact (inv (fun E' => cZ f (S ∪ E')) D).symm

theorem anf_true_iff (f : (α → Bool) → Bool) (A : Finset α) :
    anfCoeff f A = true ↔ cZ f A = 1 := by
  rw [← Z_anfCoeff]
  cases anfCoeff f A <;> simp [Z]

theorem part_bc (f : (α → Bool) → Bool) (S : Finset α) (_hS : S.Nonempty) :
    ((∀ y : α → Bool, cubeSum f S y = true) ↔ IsMaxSupport f S) ∧
      ((∀ y : α → Bool, cubeSum f S y = false) ↔ ∀ A : Finset α, S ⊆ A → ¬ IsSupport f A) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    have hc : ∀ D : Finset α, Disjoint D S →
        cZ f (S ∪ D) = (((2 : ℕ) ^ D.card : ℕ) : ZMod 2) := by
      intro D hD
      rw [coeff_inv f S D hD]
      simp only [h, Z, if_true, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · unfold IsSupport
      rw [anf_true_iff]
      have := hc ∅ (Finset.disjoint_empty_left S)
      simpa using this
    · intro B hSB hB
      unfold IsSupport at hB
      rw [anf_true_iff] at hB
      have hd : Disjoint (B \ S) S := Finset.sdiff_disjoint
      have := hc (B \ S) hd
      rw [Finset.union_sdiff_of_subset hSB.1, two_pow_zmod] at this
      have hne : (B \ S).card ≠ 0 := by
        rw [Ne, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, not_not]
        exact Finset.sdiff_nonempty.mpr (fun h => hSB.2 h)
      rw [if_neg hne] at this
      rw [this] at hB
      exact zero_ne_one hB
  · rintro ⟨hSup, hmax⟩ y
    rw [lemma_a]
    have : Finset.univ.filter (fun A : Finset α =>
        S ⊆ A ∧ anfCoeff f A = true ∧ ∀ i ∈ A \ S, y i = true) = {S} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hSA, hA, -⟩
        by_contra hne
        exact hmax A (Finset.ssubset_iff_subset_ne.mpr ⟨hSA, Ne.symm hne⟩) hA
      · rintro rfl
        exact ⟨le_refl _, hSup, by simp⟩
    rw [this]
    simp
  · intro h A hSA hA
    unfold IsSupport at hA
    rw [anf_true_iff] at hA
    have hd : Disjoint (A \ S) S := Finset.sdiff_disjoint
    have := coeff_inv f S (A \ S) hd
    rw [Finset.union_sdiff_of_subset hSA] at this
    simp only [h, Z, Bool.false_eq_true, if_false, Finset.sum_const_zero] at this
    rw [this] at hA
    exact zero_ne_one hA
  · intro h y
    rw [lemma_a]
    have : Finset.univ.filter (fun A : Finset α =>
        S ⊆ A ∧ anfCoeff f A = true ∧ ∀ i ∈ A \ S, y i = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro A - ⟨hSA, hA, -⟩
      exact h A hSA hA
    rw [this]
    simp

theorem lemma_2_1 (f : (α → Bool) → Bool) :
    (∀ (S : Finset α) (y : α → Bool),
      cubeSum f S y = decide (Odd (Finset.univ.filter (fun A : Finset α =>
        S ⊆ A ∧ anfCoeff f A = true ∧ ∀ i ∈ A \ S, y i = true)).card)) ∧
    (∀ S : Finset α, S.Nonempty →
      ((∀ y : α → Bool, cubeSum f S y = true) ↔ IsMaxSupport f S) ∧
      ((∀ y : α → Bool, cubeSum f S y = false) ↔ ∀ A : Finset α, S ⊆ A → ¬ IsSupport f A)) :=
  ⟨lemma_a f, part_bc f⟩

end L21Proof

end ParityCubes

open ParityCubes in
theorem solution {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → Bool) :
    (∀ (S : Finset α) (y : α → Bool),
      cubeSum f S y = decide (Odd (Finset.univ.filter (fun A : Finset α =>
        S ⊆ A ∧ anfCoeff f A = true ∧ ∀ i ∈ A \ S, y i = true)).card)) ∧
    (∀ S : Finset α, S.Nonempty →
      ((∀ y : α → Bool, cubeSum f S y = true) ↔ IsMaxSupport f S) ∧
      ((∀ y : α → Bool, cubeSum f S y = false) ↔ ∀ A : Finset α, S ⊆ A → ¬ IsSupport f A)) :=
  L21Proof.lemma_2_1 f

