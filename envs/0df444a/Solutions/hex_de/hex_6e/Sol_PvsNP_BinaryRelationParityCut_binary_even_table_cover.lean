-- Prove2me | solution 1 for PvsNP.BinaryRelationParityCut.binary_even_table_cover
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T06:14:15.882449+00:00
-- url     : https://prove2.me/submissions/dca3d8f4-ffdb-43a2-b188-2d6f86da8aa0

import Mathlib

set_option autoImplicit false

namespace PvsNP.BinaryRelationParityCut

abbrev Triple := Bool × Bool × Bool

def majority (a b c : Bool) : Bool := if a = b then a else c

def merge (a b c : Triple) : Triple :=
  (majority a.1 b.1 c.1, majority a.2.1 b.2.1 c.2.1, majority a.2.2 b.2.2 c.2.2)

def even (a : Triple) : Bool := (a.1 ^^ a.2.1) == a.2.2

def slot (a : Triple) : Fin 3 → Bool := ![a.1, a.2.1, a.2.2]

theorem slot_merge (a b c : Triple) (i : Fin 3) :
    slot (merge a b c) i = majority (slot a i) (slot b i) (slot c i) := by
  fin_cases i <;> rfl

/-- Every relation of two Boolean coordinates is closed under majority,
since the majority pair must be one of the input pairs. -/
theorem majority_pair (a b c : Bool × Bool) :
    let pair := (majority a.1 b.1 c.1, majority a.2 b.2 c.2)
    pair = a ∨ pair = b ∨ pair = c := by
  revert a b c
  decide

theorem odd_merge_of_distinct_evens (a b c : Triple)
    (ea : even a = true) (eb : even b = true) (ec : even c = true)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : even (merge a b c) = false := by
  revert a b c
  decide

abbrev Table (n : ℕ) := Fin n → Triple

def tableMerge {n : ℕ} (a b c : Table n) : Table n := fun i => merge (a i) (b i) (c i)

def bitAt {n : ℕ} (table : Table n) (address : Fin n × Fin 3) : Bool :=
  slot (table address.1) address.2

structure BinaryTest (n : ℕ) where
  first : Fin n × Fin 3
  second : Fin n × Fin 3
  valid : Bool × Bool → Prop

def BinaryTest.satisfied {n : ℕ} (check : BinaryTest n) (table : Table n) : Prop :=
  check.valid (bitAt table check.first, bitAt table check.second)

theorem BinaryTest.merge_closed {n : ℕ} (check : BinaryTest n) (a b c : Table n)
    (ha : check.satisfied a) (hb : check.satisfied b) (hc : check.satisfied c) :
    check.satisfied (tableMerge a b c) := by
  unfold satisfied
  simp only [bitAt, tableMerge, slot_merge]
  rcases majority_pair (bitAt a check.first, bitAt a check.second)
    (bitAt b check.first, bitAt b check.second) (bitAt c check.first, bitAt c check.second) with h | h | h
  · exact h.symm ▸ ha
  · exact h.symm ▸ hb
  · exact h.symm ▸ hc

/-- A majority-closed family contained in the columnwise even tables has
at most two projected values per column. Binary tests may link different
columns, so this bound does not assume independent tests at a column. -/
theorem projection_card_le_two {n : ℕ} (accepted : Finset (Table n))
    (closed : ∀ a ∈ accepted, ∀ b ∈ accepted, ∀ c ∈ accepted, tableMerge a b c ∈ accepted)
    (sound : ∀ a ∈ accepted, ∀ i, even (a i) = true) (i : Fin n) :
    (accepted.image (fun table => table i)).card ≤ 2 := by
  by_contra! more
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := Finset.two_lt_card_iff.mp more
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  have odd := odd_merge_of_distinct_evens (a i) (b i) (c i)
    (sound a ha i) (sound b hb i) (sound c hc i) xy xz yz
  have valid := sound (tableMerge a b c) (closed a ha b hb c hc) i
  simp [tableMerge, odd] at valid

theorem card_le_two_pow_of_majority_closed {n : ℕ} (accepted : Finset (Table n))
    (closed : ∀ a ∈ accepted, ∀ b ∈ accepted, ∀ c ∈ accepted, tableMerge a b c ∈ accepted)
    (sound : ∀ a ∈ accepted, ∀ i, even (a i) = true) : accepted.card ≤ 2^n := by
  let rows := fun i : Fin n => accepted.image (fun table => table i)
  let inject : ↥accepted → ∀ i, ↥(rows i) :=
    fun table i => ⟨table.val i, Finset.mem_image.mpr ⟨table.val, table.property, rfl⟩⟩
  have oneToOne : Function.Injective inject := by
    intro a b same
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun same i)
  have bound := Fintype.card_le_of_injective inject oneToOne
  simp only [Fintype.card_coe, Fintype.card_pi] at bound
  refine bound.trans ?_
  calc
    ∏ i : Fin n, (rows i).card ≤ ∏ _i : Fin n, (2 : ℕ) := by
      exact Finset.prod_le_prod' fun i _ => projection_card_le_two accepted closed sound i
    _ = 2^n := by simp

theorem binary_tests_card_bound {n : ℕ} {Query : Type*} (test : Query → BinaryTest n)
    (accepted : Finset (Table n)) (exact : ∀ a, a ∈ accepted ↔ ∀ q, (test q).satisfied a)
    (sound : ∀ a ∈ accepted, ∀ i, even (a i) = true) : accepted.card ≤ 2^n := by
  apply card_le_two_pow_of_majority_closed accepted _ sound
  intro a ha b hb c hc
  exact (exact _).mpr fun q => (test q).merge_closed a b c
    ((exact a).mp ha q) ((exact b).mp hb q) ((exact c).mp hc q)

private abbrev EvenTriple := {a : Triple // even a = true}
private abbrev EvenTable (n : ℕ) := {a : Table n // ∀ i, even (a i) = true}

private def evenTableEquiv (n : ℕ) : EvenTable n ≃ (Fin n → EvenTriple) where
  toFun table i := ⟨table.val i, table.property i⟩
  invFun table := ⟨fun i => (table i).val, fun i => (table i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Any cover of the even tables by sound families of binary tests requires
at least two to the power of the number of columns members. -/
theorem binary_cover_card_lower (n : ℕ) {Index Query : Type*} [Fintype Index]
    (test : Index → Query → BinaryTest n) (accepted : Index → Finset (Table n))
    (exact : ∀ i a, a ∈ accepted i ↔ ∀ q, (test i q).satisfied a)
    (sound : ∀ i a, a ∈ accepted i → ∀ j, even (a j) = true)
    (cover : ∀ a : Table n, (∀ j, even (a j) = true) → ∃ i, a ∈ accepted i) :
    2^n ≤ Fintype.card Index := by
  classical
  let inject : EvenTable n → Σ i, ↥(accepted i) := fun a =>
    ⟨(cover a.val a.property).choose, ⟨a.val, (cover a.val a.property).choose_spec⟩⟩
  let recovers (pair : Σ i, ↥(accepted i)) : Table n := pair.2.val
  have oneToOne : Function.Injective inject := by
    intro a b same
    exact Subtype.ext (congrArg recovers same)
  have evenCount : Fintype.card (EvenTable n) = 4^n := by
    rw [Fintype.card_congr (evenTableEquiv n), Fintype.card_pi_const]
    have count : Fintype.card EvenTriple = 4 := by decide
    rw [count]
  have bound := Fintype.card_le_of_injective inject oneToOne
  rw [evenCount, Fintype.card_sigma] at bound
  have total : (∑ i : Index, Fintype.card ↥(accepted i)) ≤ Fintype.card Index * 2^n := by
    calc
      _ ≤ ∑ _i : Index, (2^n : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa using binary_tests_card_bound (test i) (accepted i) (exact i) (sound i)
      _ = _ := by simp
  have square : (4 : ℕ)^n = 2^n * 2^n := by rw [← mul_pow]; rfl
  have lower := bound.trans total
  rw [square] at lower
  exact Nat.le_of_mul_le_mul_right lower (Nat.two_pow_pos n)

def fixedFirst {n : ℕ} (first : Fin n → Bool) (query : Fin n × Bool) : BinaryTest n :=
  if query.2 then ⟨(query.1, 1), (query.1, 2), fun bits =>
    even (first query.1, bits.1, bits.2) = true⟩
  else ⟨(query.1, 0), (query.1, 0), fun bits => bits.1 = first query.1⟩

/-- Fix one bit per column and test the parity of the other two bits. This
supplies a cover with exactly the number of members in the lower bound. -/
theorem fixed_first_cover {n : ℕ} (table : Table n) :
    (∃ first : Fin n → Bool, ∀ q, (fixedFirst first q).satisfied table) ↔
      ∀ i, even (table i) = true := by
  constructor
  · rintro ⟨first, holds⟩ i
    have matchBit : (table i).1 = first i := holds (i, false)
    have parity : even (first i, (table i).2.1, (table i).2.2) = true := holds (i, true)
    rw [← matchBit] at parity
    exact parity
  · intro evenTable
    refine ⟨fun i => (table i).1, ?_⟩
    rintro ⟨i, flag⟩
    cases flag
    · rfl
    · exact evenTable i

end PvsNP.BinaryRelationParityCut


open PvsNP.BinaryRelationParityCut

theorem solution (n : ℕ) {Index Query : Type*} [Fintype Index]
    (addresses : Index → Query → (Fin n × Fin 3) × (Fin n × Fin 3))
    (test : Index → Query → Bool × Bool → Prop)
    (accepted : Index → Finset (Fin n → Bool × Bool × Bool))
    (describes : let bit := fun (table : Fin n → Bool × Bool × Bool) (address : Fin n × Fin 3) =>
        let row := table address.1
        (![row.1, row.2.1, row.2.2] : Fin 3 → Bool) address.2
      ∀ i table, table ∈ accepted i ↔ ∀ q,
        test i q (bit table (addresses i q).1, bit table (addresses i q).2))
    (sound : ∀ i table, table ∈ accepted i → ∀ j,
      ((table j).1 ^^ (table j).2.1) = (table j).2.2)
    (cover : ∀ table : Fin n → Bool × Bool × Bool,
      (∀ j, ((table j).1 ^^ (table j).2.1) = (table j).2.2) → ∃ i, table ∈ accepted i) :
    2^n ≤ Fintype.card Index := by
  let tests : Index → Query → BinaryTest n := fun i q =>
    ⟨(addresses i q).1, (addresses i q).2, test i q⟩
  apply binary_cover_card_lower n tests accepted describes
  · intro i table member j
    exact beq_iff_eq.mpr (sound i table member j)
  · intro table evenTable
    exact cover table (fun j => beq_iff_eq.mp (evenTable j))

#print axioms solution
