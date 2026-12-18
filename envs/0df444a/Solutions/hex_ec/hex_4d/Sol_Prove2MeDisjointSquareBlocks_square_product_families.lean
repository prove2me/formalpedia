-- Prove2me | solution 1 for Prove2MeDisjointSquareBlocks.square_product_families
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:03:47.611957+00:00
-- url     : https://prove2.me/submissions/3c2e8abc-1825-4e3d-9208-74daa0558ad8

import Definitions.hex_8e.hex_9b.Def_Prove2MeDisjointSquareBlocks

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/UlasDisjointSquareBlocksBasic.lean, lean/Conjectures/UlasDisjointSquareBlocksParity.lean, lean/Conjectures/UlasDisjointSquareBlocksAffine.lean, lean/Conjectures/UlasDisjointSquareBlocksConstruction.lean, lean/Conjectures/UlasDisjointSquareBlocksReduction.lean, lean/Conjectures/UlasDisjointSquareBlocksSquareclass.lean, lean/Conjectures/UlasDisjointSquareBlocksOddCount.lean, lean/Conjectures/UlasDisjointSquareBlocksOddPrime.lean, lean/Conjectures/UlasDisjointSquareBlocks.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem Nat.isSquare_iff_even_factorization {n : ℕ} :
    IsSquare n ↔ ∀ p, p.Prime → Even (n.factorization p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  constructor
  · rintro ⟨r, rfl⟩ p _
    have hr : r ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.factorization_mul hr hr]
    exact ⟨r.factorization p, by simp⟩
  · intro h
    refine ⟨n.factorization.prod (fun p k => p ^ (k / 2)), ?_⟩
    rw [← Finsupp.prod_mul]
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn.ne']
    apply Finsupp.prod_congr
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
    obtain ⟨k, hk⟩ := h p hpp
    rw [hk, ← pow_add]
    congr 1
    omega

theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.UlasDisjointSquareBlocksBasic.lean

/-!
# Ulas's disjoint-block square-product conjecture

This file models the literal collections in Ulas, *On products of disjoint
blocks of consecutive integers*, Enseign. Math. 51 (2005), 331--334,
equations (1)--(2) and Conjecture 4 (p. 333). A start `a` represents
`a+1, ..., a+length`, and every start is positive.

The union and infinitude lemmas are components of the argument recorded in
`results/ulas-disjoint-square-blocks/PROOF.md`, sections 1 and 4. They do not
assert that the analytic or square-class inputs of that proof have been
formalized.
-/

open Finset

namespace UlasDisjointSquareBlocks

/-- Product of the `length` consecutive positive integers following `a`. -/
def blockProduct (length a : ℕ) : ℕ :=
  ∏ i ∈ Finset.range length, (a + i + 1)

/-- Ordered starts must leave their two blocks disjoint. -/
def Separated (length : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → a + length ≤ b

/-- A finite collection of disjoint positive-start blocks with square product. -/
def Valid (length : ℕ) (s : Finset ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ Separated length s ∧
    IsSquare (∏ a ∈ s, blockProduct length a)

/-- The starts of a valid collection all lie at or above `T`. -/
def ValidAbove (length T : ℕ) (s : Finset ℕ) : Prop :=
  Valid length s ∧ ∀ a ∈ s, T ≤ a

/-- A count is realizable above the specified lower endpoint. -/
def CountAbove (length T count : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = count ∧ ValidAbove length T s

/-- A fixed count can be realized arbitrarily far to the right. -/
def Repeatable (length count : ℕ) : Prop :=
  ∀ T, CountAbove length T count

/-- The actual set of finite collections of a specified cardinality. -/
def solutions (length count : ℕ) : Set (Finset ℕ) :=
  {s | s.card = count ∧ Valid length s}

/-- Ulas's original all-sufficiently-large-count assertion, at fixed length. -/
def EventuallyInfinite (length : ℕ) : Prop :=
  ∃ R : ℕ, ∀ count ≥ R, (solutions length count).Infinite

/-- The original conjecture, with the length fixed before the threshold. -/
def UlasConjecture : Prop :=
  ∀ length : ℕ, 5 ≤ length → EventuallyInfinite length

@[simp] theorem valid_empty (length : ℕ) : Valid length ∅ := by
  simp [Valid, Separated, IsSquare.one]

@[simp] theorem validAbove_empty (length T : ℕ) : ValidAbove length T ∅ := by
  simp [ValidAbove]

@[simp] theorem countAbove_zero (length T : ℕ) : CountAbove length T 0 :=
  ⟨∅, rfl, validAbove_empty length T⟩

@[simp] theorem repeatable_zero (length : ℕ) : Repeatable length 0 :=
  countAbove_zero length

theorem ValidAbove.mono {length T U : ℕ} {s : Finset ℕ}
    (h : ValidAbove length U s) (hTU : T ≤ U) : ValidAbove length T s :=
  ⟨h.1, fun a ha => hTU.trans (h.2 a ha)⟩

theorem CountAbove.mono {length T U count : ℕ}
    (h : CountAbove length U count) (hTU : T ≤ U) : CountAbove length T count := by
  obtain ⟨s, hs, hvalid⟩ := h
  exact ⟨s, hs, hvalid.mono hTU⟩

/-- A bound strictly beyond all blocks in `s`. -/
def after (length : ℕ) (s : Finset ℕ) : ℕ := s.sup id + length + 1

theorem endpoint_lt_after {length a : ℕ} {s : Finset ℕ} (ha : a ∈ s) :
    a + length < after length s := by
  have hle : a ≤ s.sup id := Finset.le_sup (f := id) ha
  simp only [after]
  omega

theorem disjoint_of_after {length : ℕ} {s t : Finset ℕ}
    (ht : ValidAbove length (after length s) t) : Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro a ha hat
  have hlt := endpoint_lt_after (length := length) ha
  have hge := ht.2 a hat
  omega

/-- Concatenating a square-product collection with one entirely to its right
preserves the literal disjoint-block and square-product conditions. -/
theorem valid_union_of_after {length : ℕ} {s t : Finset ℕ}
    (hs : Valid length s) (ht : ValidAbove length (after length s) t) :
    Valid length (s ∪ t) := by
  have hdis := disjoint_of_after ht
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hs.1 a ha
    · exact ht.1.1 a ha
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hb with hb | hb
    · exact hs.2.1 a ha b hb hab
    · exact (endpoint_lt_after (length := length) ha).le.trans (ht.2 b hb)
    · have hlt := endpoint_lt_after (length := length) hb
      have hge := ht.2 a ha
      omega
    · exact ht.1.2.1 a ha b hb hab
  · rw [Finset.prod_union hdis]
    exact hs.2.2.mul ht.1.2.2

theorem validAbove_union_of_after {length T : ℕ} {s t : Finset ℕ}
    (hs : ValidAbove length T s)
    (ht : ValidAbove length (max T (after length s)) t) :
    ValidAbove length T (s ∪ t) := by
  refine ⟨valid_union_of_after hs.1 (ht.mono (le_max_right _ _)), ?_⟩
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hs.2 a ha
  · exact (le_max_left _ _).trans (ht.2 a ha)

/-- Repeatable counts form an additive semigroup. The proof chooses the
second collection after the actual first collection's last endpoint. -/
theorem Repeatable.add {length a b : ℕ}
    (ha : Repeatable length a) (hb : Repeatable length b) :
    Repeatable length (a + b) := by
  intro T
  obtain ⟨s, hsc, hs⟩ := ha T
  obtain ⟨t, htc, ht⟩ := hb (max T (after length s))
  refine ⟨s ∪ t, ?_, validAbove_union_of_after hs ht⟩
  rw [Finset.card_union_of_disjoint (disjoint_of_after (ht.mono (le_max_right _ _))),
    hsc, htc]

theorem Repeatable.mul {length count : ℕ} (h : Repeatable length count) (k : ℕ) :
    Repeatable length (k * count) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [Nat.succ_mul] using ih.add h

/-- Unbounded largest starts imply infinitely many distinct finite
collections. This does not assert unbounded least starts. -/
theorem infinite_solutions_of_unbounded {length count : ℕ}
    (h : ∀ T, ∃ s ∈ solutions length count, ∃ a ∈ s, T < a) :
    (solutions length count).Infinite := by
  intro hfinite
  classical
  let allStarts := hfinite.toFinset.biUnion id
  obtain ⟨s, hs, a, ha, hlarge⟩ := h (allStarts.sup id)
  have hmem : a ∈ allStarts :=
    Finset.mem_biUnion.mpr ⟨s, hfinite.mem_toFinset.mpr hs, ha⟩
  have hbound : a ≤ allStarts.sup id := Finset.le_sup (f := id) hmem
  omega

theorem Repeatable.infinite {length count : ℕ} (h : Repeatable length count)
    (hcount : 0 < count) : (solutions length count).Infinite := by
  apply infinite_solutions_of_unbounded
  intro T
  obtain ⟨s, hs, hvalid⟩ := h (T + 1)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact ⟨s, ⟨hs, hvalid.1⟩, a, ha, by have := hvalid.2 a ha; omega⟩

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocksParity.lean

/-!
# Parity selection for Ulas's block construction

The finite-dimensional parity argument in section 1 of the recorded proof
selects a nonempty collection whose every factor multiplicity is even.
These lemmas formalize that argument for an arbitrary finite exponent table.
-/

open Finset

namespace UlasDisjointSquareBlocks

/-- More vectors than binary coordinates admit a nonempty subset with zero
sum. The subset is the support of a nonzero linear dependence over `ZMod 2`. -/
theorem exists_nonempty_even_selection {ι κ : Type*} [Fintype ι] [Fintype κ]
    (exponent : ι → κ → ℕ) (hcard : Fintype.card κ < Fintype.card ι) :
    ∃ s : Finset ι, s.Nonempty ∧ ∀ j, Even (∑ i ∈ s, exponent i j) := by
  classical
  let v : ι → κ → ZMod 2 := fun i j => exponent i j
  have hdep : ¬LinearIndependent (ZMod 2) v := by
    intro hind
    have h := hind.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    omega
  obtain ⟨g, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let s : Finset ι := univ.filter fun i => g i ≠ 0
  refine ⟨s, ⟨i, by simp [s, hi]⟩, ?_⟩
  intro j
  apply ZMod.natCast_eq_zero_iff_even.mp
  have hsumj := congrArg (fun f : κ → ZMod 2 => f j) hsum
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsumj
  calc
    (↑(∑ i ∈ s, exponent i j) : ZMod 2) = ∑ i ∈ s, v i j := by
      simp only [Nat.cast_sum, v]
    _ = ∑ i, g i * v i j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : g i = 0
      · simp [hi]
      · have hgi : g i = 1 := Fin.eq_one_of_ne_zero (g i) hi
        simp [hgi]
    _ = 0 := hsumj

/-- Even total multiplicity of each factor makes the entire product square. -/
theorem isSquare_prod_of_even_exponents {ι κ M : Type*} [Fintype κ]
    [CommMonoid M] (s : Finset ι) (exponent : ι → κ → ℕ) (factor : κ → M)
    (heven : ∀ j, Even (∑ i ∈ s, exponent i j)) :
    IsSquare (∏ i ∈ s, ∏ j, factor j ^ exponent i j) := by
  rw [Finset.prod_comm]
  apply Finset.isSquare_prod
  intro j _
  rw [Finset.prod_pow_eq_pow_sum]
  exact (heven j).isSquare_pow (factor j)

/-- A single nonempty selected set gives square products under every
evaluation of its factors into any commutative monoid. -/
theorem exists_nonempty_square_subfamily {ι κ : Type*} [Fintype ι] [Fintype κ]
    (factors : ι → Multiset κ) (hcard : Fintype.card κ < Fintype.card ι) :
    ∃ s : Finset ι, s.Nonempty ∧
      ∀ {M : Type*} [CommMonoid M] (value : κ → M),
        IsSquare (∏ i ∈ s, ((factors i).map value).prod) := by
  classical
  obtain ⟨s, hs, heven⟩ := exists_nonempty_even_selection
    (fun i j => (factors i).count j) hcard
  refine ⟨s, hs, ?_⟩
  intro M _ value
  have hfactor : ∀ i, ((factors i).map value).prod =
      ∏ j, value j ^ (factors i).count j := by
    intro i
    rw [Finset.prod_multiset_map_count]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Multiset.mem_toFinset] at hj
    rw [Multiset.count_eq_zero_of_notMem hj, pow_zero]
  simp_rw [hfactor]
  exact isSquare_prod_of_even_exponents s _ value heven

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocksAffine.lean

/-!
# Repeating affine square-product block families

Section 1 of the repository's Ulas argument constructs a fixed finite family
of affine starts. This file checks the exact passage from such a family to
arbitrarily distant disjoint blocks of the same fixed cardinality.
-/

open Finset

namespace UlasDisjointSquareBlocks

/-- Positive slopes and separated equal-slope offsets make an affine family
disjoint after a finite threshold. A square-product identity then gives a
repeatable block count, preserving the cardinality of the index set. -/
theorem repeatable_of_affine_family {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {length : ℕ} (hlength : 0 < length) (slope offset : ι → ℕ)
    (hslope : ∀ i ∈ s, 0 < slope i)
    (hoffset : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → slope i = slope j →
      offset i + length ≤ offset j ∨ offset j + length ≤ offset i)
    (hsquare : ∀ t : ℕ, IsSquare (∏ i ∈ s,
      blockProduct length (slope i * t + offset i))) :
    Repeatable length s.card := by
  intro T
  let t := T + s.sup offset + length + 1
  let start := fun i => slope i * t + offset i
  have htpos : 0 < t := by dsimp [t]; omega
  have hT : T ≤ t := by dsimp [t]; omega
  have hbound : ∀ i ∈ s, offset i + length ≤ t := by
    intro i hi
    have hi' := Finset.le_sup (f := offset) hi
    dsimp [t]
    omega
  have hstart : ∀ i ∈ s, t ≤ start i := by
    intro i hi
    have hsl := hslope i hi
    dsimp [start]
    nlinarith
  have hltsep : ∀ i ∈ s, ∀ j ∈ s, slope i < slope j →
      start i + length ≤ start j := by
    intro i hi j _ hij
    have hib := hbound i hi
    have hm : (slope i + 1) * t ≤ slope j * t :=
      Nat.mul_le_mul_right t hij
    dsimp [start]
    nlinarith
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      start i + length ≤ start j ∨ start j + length ≤ start i := by
    intro i hi j hj hij
    rcases lt_trichotomy (slope i) (slope j) with hlt | heq | hgt
    · exact Or.inl (hltsep i hi j hj hlt)
    · rcases hoffset i hi j hj hij heq with hle | hle
      · left
        dsimp [start]
        rw [heq]
        omega
      · right
        dsimp [start]
        rw [heq]
        omega
    · exact Or.inr (hltsep j hj i hi hgt)
  have hinj : Set.InjOn start s := by
    intro i hi j hj heq
    by_contra hij
    rcases hpair i hi j hj hij with hle | hle <;> omega
  refine ⟨s.image start, Finset.card_image_of_injOn hinj, ?_⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact htpos.trans_le (hstart i hi)
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := by intro h; subst j; omega
    rcases hpair i hi j hj hij with hle | hle
    · exact hle
    · omega
  · rw [Finset.prod_image hinj]
    exact hsquare t
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hT.trans (hstart i hi)

/-- An overfull finite factor encoding of affine block products supplies a
positive repeatable count. Its selected subset is fixed before the tail
threshold, because the parity relation holds for every evaluation parameter. -/
theorem exists_repeatable_of_factor_encoding {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {length : ℕ} (hlength : 0 < length) (slope offset : ι → ℕ)
    (hslope : ∀ i, 0 < slope i)
    (hoffset : ∀ i j, i ≠ j → slope i = slope j →
      offset i + length ≤ offset j ∨ offset j + length ≤ offset i)
    (factors : ι → Multiset κ) (value : ℕ → κ → ℚ)
    (hencoding : ∀ t i, (blockProduct length (slope i * t + offset i) : ℚ) =
      ((factors i).map (value t)).prod)
    (hcard : Fintype.card κ < Fintype.card ι) :
    ∃ count : ℕ, 0 < count ∧ Repeatable length count := by
  obtain ⟨s, hs, hsquare⟩ := exists_nonempty_square_subfamily factors hcard
  refine ⟨s.card, Finset.card_pos.mpr hs,
    repeatable_of_affine_family s hlength slope offset
      (fun i _ => hslope i) (fun i _ j _ => hoffset i j) ?_⟩
  intro t
  apply Rat.isSquare_natCast_iff.mp
  rw [Nat.cast_prod]
  simp_rw [hencoding]
  exact hsquare (value t)

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocksConstruction.lean

/-!
# Constructing a positive repeatable block count

This implements section 1 of the recorded Ulas argument. We use the
divisors `1, ..., n` of `n!`, where the harmonic sum exceeds the block
length. Denominator coordinates replace the proof's prime coordinates;
there are still only finitely many extra coordinates, independent of the
number of candidate blocks. The selected parity relation makes the entire
affine product square for every natural parameter.
-/

open Finset

namespace UlasDisjointSquareBlocks

/-- The harmonic sums supply enough distinct affine block candidates. -/
theorem exists_factorial_divisor_surplus (length : ℕ) :
    ∃ n : ℕ, 0 < n ∧ length * n.factorial <
      ∑ d : Fin n, n.factorial / (d.val + 1) := by
  let n : ℕ := ⌊Real.exp (length + 1)⌋₊
  have hh : (length : ℝ) < harmonic n := by
    have h := log_le_harmonic_floor (Real.exp (length + 1))
      (Real.exp_nonneg _)
    rw [Real.log_exp] at h
    dsimp [n]
    linarith
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    simp only [this, harmonic_zero, Rat.cast_zero] at hh
    exact (not_lt_of_ge (Nat.cast_nonneg length)) hh
  refine ⟨n, hn, ?_⟩
  have hsum : (↑(∑ d : Fin n, n.factorial / (d.val + 1)) : ℝ) =
      (n.factorial : ℝ) * harmonic n := by
    rw [Nat.cast_sum]
    calc
      (∑ d : Fin n, (↑(n.factorial / (d.val + 1)) : ℝ)) =
          ∑ d : Fin n, (n.factorial : ℝ) * (↑(d.val + 1))⁻¹ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Nat.cast_div_charZero (Nat.dvd_factorial (Nat.succ_pos _) d.isLt),
          div_eq_mul_inv]
      _ = (n.factorial : ℝ) * harmonic n := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [Finset.sum_range]
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := mul_lt_mul_of_pos_left hh hfact
  rw [← hsum] at h
  norm_cast at h
  simpa [Nat.mul_comm] using h

/-- Candidate blocks are indexed by a divisor and a multiple of the length. -/
abbrev AffineCandidate (n m : ℕ) :=
  (d : Fin n) × Fin (n.factorial / (d.val + 1) * m)

/-- Coordinates consist of denominators and the common finite root interval. -/
abbrev AffineCoordinate (length n m : ℕ) := Fin n ⊕ Fin (length * n.factorial * m)

def candidateSlope {n m : ℕ} (x : AffineCandidate n m) : ℕ :=
  n.factorial / (x.1.val + 1)

def candidateOffset (length : ℕ) {n m : ℕ} (x : AffineCandidate n m) : ℕ :=
  length * x.2.val

theorem candidateSlope_pos {n m : ℕ} (x : AffineCandidate n m) :
    0 < candidateSlope x := by
  apply Nat.div_pos
  · exact Nat.le_of_dvd (Nat.factorial_pos n)
      (Nat.dvd_factorial (Nat.succ_pos _) x.1.isLt)
  · exact Nat.succ_pos _

theorem factorial_quotient_injective {n : ℕ} {d e : Fin n}
    (h : n.factorial / (d.val + 1) = n.factorial / (e.val + 1)) : d = e := by
  have hd : (d.val + 1) * (n.factorial / (d.val + 1)) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos _) d.isLt)
  have he : (e.val + 1) * (n.factorial / (e.val + 1)) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos _) e.isLt)
  have hpos : 0 < n.factorial / (e.val + 1) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n)
      (Nat.dvd_factorial (Nat.succ_pos _) e.isLt)) (Nat.succ_pos _)
  apply Fin.ext
  rw [h] at hd
  nlinarith

theorem candidateOffset_separated {length n m : ℕ}
    (x y : AffineCandidate n m) (hxy : x ≠ y)
    (hslope : candidateSlope x = candidateSlope y) :
    candidateOffset length x + length ≤ candidateOffset length y ∨
      candidateOffset length y + length ≤ candidateOffset length x := by
  obtain ⟨d, i⟩ := x
  obtain ⟨e, j⟩ := y
  have hde : d = e := factorial_quotient_injective hslope
  subst e
  have hij : i ≠ j := by intro h; subst j; exact hxy rfl
  have hij' : i.val ≠ j.val := by exact fun h => hij (Fin.ext h)
  dsimp [candidateOffset]
  rcases lt_or_gt_of_ne hij' with hij' | hji'
  · left
    nlinarith
  · right
    nlinarith

theorem coordinate_card_lt_candidate_card {length n : ℕ}
    (hsurplus : length * n.factorial < ∑ d : Fin n, n.factorial / (d.val + 1)) :
    Fintype.card (AffineCoordinate length n (n + 1)) <
      Fintype.card (AffineCandidate n (n + 1)) := by
  simp only [AffineCoordinate, AffineCandidate, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma]
  rw [← Finset.sum_mul]
  nlinarith

theorem candidate_root_bound {length n m : ℕ} (x : AffineCandidate n m)
    (i : Fin length) :
    0 < (x.1.val + 1) * (length * x.2.val + i.val + 1) ∧
      (x.1.val + 1) * (length * x.2.val + i.val + 1) ≤ length * n.factorial * m := by
  refine ⟨Nat.mul_pos (Nat.succ_pos _) (by omega), ?_⟩
  calc
    (x.1.val + 1) * (length * x.2.val + i.val + 1)
        ≤ (x.1.val + 1) * (length * (x.2.val + 1)) := by
          apply Nat.mul_le_mul_left
          nlinarith [i.isLt]
    _ ≤ (x.1.val + 1) * (length * (n.factorial / (x.1.val + 1) * m)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ x.2.isLt)
    _ = length * n.factorial * m := by
          have hd := Nat.mul_div_cancel'
            (Nat.dvd_factorial (Nat.succ_pos x.1.val) x.1.isLt)
          calc
            _ = length * ((x.1.val + 1) *
                (n.factorial / (x.1.val + 1))) * m := by ring
            _ = _ := by rw [hd]

def candidateRoot {length n m : ℕ} (x : AffineCandidate n m) (i : Fin length) :
    Fin (length * n.factorial * m) :=
  ⟨(x.1.val + 1) * (length * x.2.val + i.val + 1) - 1,
    by have h := candidate_root_bound x i; omega⟩

def candidateFactors {length n m : ℕ} (x : AffineCandidate n m) :
    Multiset (AffineCoordinate length n m) :=
  (Finset.univ : Finset (Fin length)).val.bind fun i =>
    {Sum.inr (candidateRoot x i), Sum.inl x.1}

def coordinateValue {length n m : ℕ} (t : ℕ) : AffineCoordinate length n m → ℚ
  | Sum.inl d => (d.val + 1 : ℚ)⁻¹
  | Sum.inr k => (n.factorial : ℚ) * t + k.val + 1

theorem coordinateValue_pair {length n m : ℕ} (t : ℕ)
    (x : AffineCandidate n m) (i : Fin length) :
    coordinateValue t (Sum.inr (candidateRoot x i)) *
      coordinateValue (length := length) (m := m) t (Sum.inl x.1) =
        (candidateSlope x * t + candidateOffset length x + i.val + 1 : ℕ) := by
  have hd : x.1.val + 1 ∣ n.factorial :=
    Nat.dvd_factorial (Nat.succ_pos _) x.1.isLt
  have hroot : (candidateRoot x i).val + 1 =
      (x.1.val + 1) * (length * x.2.val + i.val + 1) := by
    have h := candidate_root_bound x i
    dsimp [candidateRoot]
    omega
  have hrootQ : ((candidateRoot x i).val : ℚ) + 1 =
      (x.1.val + 1 : ℚ) * (length * x.2.val + i.val + 1) := by
    exact_mod_cast hroot
  dsimp [coordinateValue, candidateSlope, candidateOffset]
  push_cast
  rw [Nat.cast_div_charZero hd]
  calc
    ((n.factorial : ℚ) * t + (candidateRoot x i).val + 1) * (x.1.val + 1 : ℚ)⁻¹ =
        ((n.factorial : ℚ) * t +
          (x.1.val + 1) * (length * x.2.val + i.val + 1)) * (x.1.val + 1 : ℚ)⁻¹ := by
      rw [add_assoc, hrootQ]
    _ = _ := by
      have hnonzero : (x.1.val + 1 : ℚ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring

theorem candidateFactors_encoding {length n m : ℕ} (t : ℕ)
    (x : AffineCandidate n m) :
    (blockProduct length (candidateSlope x * t + candidateOffset length x) : ℚ) =
      ((candidateFactors (length := length) x).map (coordinateValue t)).prod := by
  unfold candidateFactors
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_map_val]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, coordinateValue_pair]
  rw [blockProduct, Nat.cast_prod, Finset.prod_range]

/-- The unconditional affine-parity component of Ulas's argument: at every
positive length there is a fixed positive number of disjoint square-product
blocks that can be placed beyond any prescribed lower endpoint. -/
theorem exists_positive_repeatable_count (length : ℕ) (hlength : 0 < length) :
    ∃ count : ℕ, 0 < count ∧ Repeatable length count := by
  obtain ⟨n, _, hsurplus⟩ := exists_factorial_divisor_surplus length
  exact exists_repeatable_of_factor_encoding hlength
    (candidateSlope (n := n) (m := n + 1)) (candidateOffset length)
    candidateSlope_pos candidateOffset_separated
    candidateFactors coordinateValue candidateFactors_encoding
    (coordinate_card_lt_candidate_card hsurplus)

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocksReduction.lean

/-!
# Reduction to repeatable counts and prime-avoiding tails

This is the exact-cardinality step in section 4 of the existing written
proof of Ulas's conjecture. The hypotheses below are the conclusions of
sections 1--3, not project axioms. They remain explicit until those parts
are formalized. The final result concerns infinitely many distinct
collections, without requiring all their least starts to tend to infinity.

The finite cyclic-semigroup step is expressed using Mathlib's general
numerical-semigroup conductor theorem `Nat.exists_mem_closure_of_ge`.
-/

open Finset

namespace UlasDisjointSquareBlocks

noncomputable section

/-- A prescribed block-count residue can be achieved above `T`. -/
def ResidueAbove (length modulus T a : ℕ) : Prop :=
  ∃ count, CountAbove length T count ∧ count % modulus = a % modulus

/-- A residue can be achieved beyond every finite lower endpoint. -/
def PersistentResidue (length modulus a : ℕ) : Prop :=
  ∀ T, ResidueAbove length modulus T a

theorem PersistentResidue.congr {length modulus a b : ℕ}
    (h : PersistentResidue length modulus a) (hab : a % modulus = b % modulus) :
    PersistentResidue length modulus b := by
  intro T
  obtain ⟨count, hc, heq⟩ := h T
  exact ⟨count, hc, heq.trans hab⟩

theorem persistentResidue_zero (length modulus : ℕ) :
    PersistentResidue length modulus 0 := by
  intro T
  exact ⟨0, countAbove_zero length T, rfl⟩

/-- Persistent residues are closed under addition, because the second
collection can be chosen beyond the last endpoint of the first. -/
theorem PersistentResidue.add {length modulus a b : ℕ}
    (ha : PersistentResidue length modulus a)
    (hb : PersistentResidue length modulus b) :
    PersistentResidue length modulus (a + b) := by
  intro T
  obtain ⟨na, ⟨s, hsc, hs⟩, hna⟩ := ha T
  obtain ⟨nb, ⟨t, htc, ht⟩, hnb⟩ := hb (max T (after length s))
  refine ⟨na + nb, ⟨s ∪ t, ?_, validAbove_union_of_after hs ht⟩, ?_⟩
  · rw [Finset.card_union_of_disjoint
      (disjoint_of_after (ht.mono (le_max_right _ _))), hsc, htc]
  · rw [Nat.add_mod, hna, hnb, ← Nat.add_mod]

/-- Natural numbers whose residue is achievable beyond every endpoint. -/
def persistentResidueMonoid (length modulus : ℕ) : AddSubmonoid ℕ where
  carrier := {a | PersistentResidue length modulus a}
  zero_mem' := persistentResidue_zero length modulus
  add_mem' := fun ha hb => ha.add hb

@[simp] theorem mem_persistentResidueMonoid {length modulus a : ℕ} :
    a ∈ persistentResidueMonoid length modulus ↔ PersistentResidue length modulus a :=
  Iff.rfl

/-- Every modulus lies in its zero residue, represented by the empty collection. -/
theorem modulus_mem_persistentResidueMonoid (length modulus : ℕ) :
    modulus ∈ persistentResidueMonoid length modulus := by
  apply (persistentResidue_zero length modulus).congr
  simp

/-- A decreasing sequence of finite sets stabilizes. -/
theorem antitone_finset_stabilizes {α : Type*} [DecidableEq α]
    (s : ℕ → Finset α) (hanti : ∀ T U, T ≤ U → s U ⊆ s T) :
    ∃ T, ∀ U ≥ T, s U = s T := by
  classical
  have hex : ∃ k : ℕ, ∃ T, (s T).card = k := ⟨(s 0).card, 0, rfl⟩
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  refine ⟨T, fun U hTU => ?_⟩
  apply Finset.eq_of_subset_of_card_le (hanti T U hTU)
  have hmin : Nat.find hex ≤ (s U).card := Nat.find_min' hex ⟨U, rfl⟩
  omega

/-- The finite set of possible count residues at a given tail. -/
def availableResidues (length modulus T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range modulus).filter
    (fun a => ∃ count, CountAbove length T count ∧ count % modulus = a)

theorem availableResidues_antitone (length modulus : ℕ) :
    ∀ T U, T ≤ U → availableResidues length modulus U ⊆
      availableResidues length modulus T := by
  classical
  intro T U hTU a ha
  obtain ⟨haRange, count, hcount, hmod⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨haRange, count, hcount.mono hTU, hmod⟩

/-- Beyond one threshold, every currently available residue is persistent. -/
theorem exists_residue_stabilization (length modulus : ℕ) (hmodulus : 0 < modulus) :
    ∃ T, ∀ a, ResidueAbove length modulus T a →
      PersistentResidue length modulus a := by
  classical
  obtain ⟨T, hT⟩ := antitone_finset_stabilizes (availableResidues length modulus)
    (availableResidues_antitone length modulus)
  refine ⟨T, fun a ha U => ?_⟩
  by_cases hUT : U ≤ T
  · obtain ⟨count, hc, heq⟩ := ha
    exact ⟨count, hc.mono hUT, heq⟩
  · have hmem : a % modulus ∈ availableResidues length modulus T := by
      obtain ⟨count, hc, heq⟩ := ha
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hmodulus), count, hc, heq⟩
    rw [← hT U (by omega)] at hmem
    obtain ⟨_, count, hc, heq⟩ := Finset.mem_filter.mp hmem
    exact ⟨count, hc, heq⟩

/-- Sections 2 and 3 of the written proof are precisely this hypothesis
for the primes dividing a chosen repeatable count. -/
def PrimeAvoidingTails (length modulus : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ modulus → ∀ T,
    ∃ count, CountAbove length T count ∧ ¬q ∣ count

/-- The tail hypotheses imply prime avoidance inside the persistent
residue monoid; the realizing count may depend on the tail. -/
theorem persistent_prime_avoidance {length modulus : ℕ}
    (hmodulus : 0 < modulus) (havoid : PrimeAvoidingTails length modulus) :
    ∀ q : ℕ, q.Prime → q ∣ modulus →
      ∃ count ∈ persistentResidueMonoid length modulus, ¬q ∣ count := by
  obtain ⟨T, hT⟩ := exists_residue_stabilization length modulus hmodulus
  intro q hq hqm
  obtain ⟨count, hc, hnot⟩ := havoid q hq hqm T
  exact ⟨count, hT count ⟨count, hc, rfl⟩, hnot⟩

/-- With no prime obstruction, every residue is achievable arbitrarily
far out. No probabilistic or number-theoretic input is hidden here. -/
theorem all_residues_of_prime_avoidance {length modulus : ℕ}
    (hmodulus : 0 < modulus) (havoid : PrimeAvoidingTails length modulus) :
    ∀ a, PersistentResidue length modulus a := by
  let M := persistentResidueMonoid length modulus
  have hGcd : Nat.setGcd (M : Set ℕ) = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro q hq hqd
    have hqm : q ∣ modulus :=
      hqd.trans (Nat.setGcd_dvd_of_mem (modulus_mem_persistentResidueMonoid length modulus))
    obtain ⟨count, hc, hnot⟩ := persistent_prime_avoidance hmodulus havoid q hq hqm
    exact hnot (hqd.trans (Nat.setGcd_dvd_of_mem hc))
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (M : Set ℕ)
  intro a
  have hbound : N ≤ N * modulus + a :=
    (Nat.le_mul_of_pos_right N hmodulus).trans (Nat.le_add_right _ _)
  have hmem : N * modulus + a ∈ M := by
    have hh := hN (N * modulus + a) hbound (by simp [hGcd])
    simpa only [AddSubmonoid.closure_eq] using hh
  exact (show PersistentResidue length modulus (N * modulus + a) from hmem).congr
    (by simp [Nat.add_mod])

/-- Adding one positive repeatable count to any fixed square collection
already produces infinitely many distinct collections. -/
theorem infinite_of_fixed_and_repeatable {length count : ℕ} {s : Finset ℕ}
    (hs : Valid length s) (hcount : 0 < count) (hrep : Repeatable length count) :
    (solutions length (s.card + count)).Infinite := by
  apply infinite_solutions_of_unbounded
  intro T
  obtain ⟨t, htc, ht⟩ := hrep (max (T + 1) (after length s))
  have hafter := ht.mono (le_max_right _ _)
  have hdis := disjoint_of_after hafter
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  refine ⟨s ∪ t, ⟨?_, valid_union_of_after hs hafter⟩, a,
    Finset.mem_union_right _ ha, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, htc]
  · have := (le_max_left (T + 1) (after length s)).trans (ht.2 a ha)
    omega

/-- The source-matched final reduction. Its two substantive inputs are
left as explicit hypotheses: a repeatable positive count (section 1) and
prime-avoiding tail counts (sections 2--3). -/
theorem eventual_infinite_of_repeatable_and_prime_avoidance {length modulus : ℕ}
    (hmodulus : 0 < modulus) (hrep : Repeatable length modulus)
    (havoid : PrimeAvoidingTails length modulus) : EventuallyInfinite length := by
  classical
  have hall := all_residues_of_prime_avoidance hmodulus havoid
  have hchoose : ∀ a : Fin modulus, ∃ s : Finset ℕ,
      Valid length s ∧ s.card % modulus = a.val := by
    intro a
    obtain ⟨count, ⟨s, hcard, hs⟩, heq⟩ := hall a.val 0
    exact ⟨s, hs.1, by simpa [hcard, Nat.mod_eq_of_lt a.isLt] using heq⟩
  choose witnesses hwitness hresidue using hchoose
  let B := Finset.univ.sup (fun a : Fin modulus => (witnesses a).card)
  refine ⟨B + modulus, fun count hlarge => ?_⟩
  let a : Fin modulus := ⟨count % modulus, Nat.mod_lt _ hmodulus⟩
  let s := witnesses a
  have hsc : s.card ≤ B :=
    Finset.le_sup (f := fun a : Fin modulus => (witnesses a).card) (Finset.mem_univ a)
  have hle : s.card ≤ count := by omega
  have hcong : count ≡ s.card [MOD modulus] := by
    change count % modulus = s.card % modulus
    exact (hresidue a).symm
  have hdiv : modulus ∣ count - s.card := (Nat.modEq_iff_dvd' hle).mp hcong.symm
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra h
    have hkzero : k = 0 := by omega
    simp [hkzero] at hk
    omega
  have hdecomp : s.card + k * modulus = count := by
    rw [Nat.mul_comm k modulus, ← hk]
    omega
  rw [← hdecomp]
  exact infinite_of_fixed_and_repeatable (hwitness a)
    (Nat.mul_pos hkpos hmodulus) (hrep.mul k)

/-- An all-length formulation of the remaining obligations. -/
theorem ulasConjecture_of_inputs
    (h : ∀ length : ℕ, 5 ≤ length → ∃ modulus : ℕ,
      0 < modulus ∧ Repeatable length modulus ∧ PrimeAvoidingTails length modulus) :
    UlasConjecture := by
  intro length hlength
  obtain ⟨modulus, hm, hrep, havoid⟩ := h length hlength
  exact eventual_infinite_of_repeatable_and_prime_avoidance hm hrep havoid

end

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocksSquareclass.lean

/-!
# Binary squareclasses of blocks

The primes up to the largest entry suffice to test whether a product is a
square. Chebyshev's upper bound lets the number of available starts exceed
any fixed multiple of the number of these coordinates.
-/

open Finset Filter

namespace UlasDisjointSquareBlocks

abbrev PrimeCoord (X : ℕ) := ↥(Nat.primesLE X)
abbrev Squareclass (X : ℕ) := PrimeCoord X → ZMod 2

/-- Prime exponent parities, restricted to the primes at most `X`. -/
def squareclass (X n : ℕ) : Squareclass X := fun p => n.factorization p

@[simp] theorem squareclass_one (X : ℕ) : squareclass X 1 = 0 := by
  ext p
  simp [squareclass]

theorem squareclass_mul {X a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    squareclass X (a * b) = squareclass X a + squareclass X b := by
  ext p
  simp [squareclass, Nat.factorization_mul ha hb]

theorem squareclass_prod {ι : Type*} {X : ℕ} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    squareclass X (∏ i ∈ s, f i) = ∑ i ∈ s, squareclass X (f i) := by
  ext p
  simp [squareclass, Nat.factorization_prod_apply hf]

theorem blockProduct_ne_zero (length a : ℕ) : blockProduct length a ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun i _ => by omega

theorem factorization_block_eq_zero {length a X p : ℕ} (ha : a + length ≤ X)
    (hp : X < p) : (blockProduct length a).factorization p = 0 := by
  unfold blockProduct
  rw [Nat.factorization_prod_apply (fun i _ => by omega)]
  apply sum_eq_zero
  intro i hi
  apply Nat.factorization_eq_zero_of_lt
  have := mem_range.mp hi
  omega

theorem isSquare_prod_blocks_iff {ι : Type*} {X length : ℕ} (s : Finset ι)
    (start : ι → ℕ) (hs : ∀ i ∈ s, start i + length ≤ X) :
    IsSquare (∏ i ∈ s, blockProduct length (start i)) ↔
      ∑ i ∈ s, squareclass X (blockProduct length (start i)) = 0 := by
  rw [← squareclass_prod _ _ (fun i _ => blockProduct_ne_zero length (start i))]
  rw [Nat.isSquare_iff_even_factorization]
  constructor
  · intro h
    ext p
    exact (h p (Nat.prime_of_mem_primesLE p.prop)).natCast_zmod_two
  · intro h p hp
    by_cases hpX : p ≤ X
    · apply ZMod.natCast_eq_zero_iff_even.mp
      exact congrFun h (⟨p, Nat.mem_primesLE.mpr ⟨hpX, hp⟩⟩ : PrimeCoord X)
    · rw [Nat.factorization_prod_apply (fun i _ => blockProduct_ne_zero length (start i)),
        sum_eq_zero (fun i hi => factorization_block_eq_zero (hs i hi) (lt_of_not_ge hpX))]
      exact ⟨0, rfl⟩

/-- Over the binary field every vector in the span is a subset sum. -/
theorem exists_subset_sum_of_mem_span {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {s : Finset ι} {v : ι → V} {x : V}
    (hx : x ∈ Submodule.span (ZMod 2) (v '' (s : Set ι))) :
    ∃ t ⊆ s, ∑ i ∈ t, v i = x := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (ZMod 2)).mp hx
  refine ⟨s.filter (fun i => c i ≠ 0), filter_subset _ _, ?_⟩
  rw [sum_filter, ← hc]
  apply sum_congr rfl
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  · simp [show c i = 1 from Fin.eq_one_of_ne_zero (c i) hi]

/-- The prime-coordinate budget is sublinear in any fixed linear cutoff. -/
theorem exists_prime_budget (A K B : ℕ) (hA : 0 < A) :
    ∃ n ≥ B, K * ((Nat.primesLE (A * n)).card + 1) < n := by
  have hbound := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  obtain ⟨C, hC⟩ := eventually_atTop.mp hbound
  let L : ℝ := (2 * (K : ℝ) + 1) * A * (Real.log 4 + 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max C (Real.exp L)) (max (B : ℝ) (2 * K + 1)))
  have hnC : C ≤ (n : ℝ) := by
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans hn.le
  have hnL : Real.exp L < (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hn
  have hnB : (B : ℝ) ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn.le
  have hnK : (2 * (K : ℝ) + 1) < n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  have hn0 : 0 < (n : ℝ) := (Real.exp_pos _).trans hnL
  have hAn : (n : ℝ) ≤ (A : ℝ) * n := by
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    nlinarith
  have hlog : L < Real.log ((A : ℝ) * n) :=
    (Real.log_lt_log (Real.exp_pos _) (hnL.trans_le hAn)).trans_le' (by simp)
  have hlog_pos : 0 < Real.log ((A : ℝ) * n) := by
    have : 0 ≤ L := by dsimp [L]; positivity
    linarith
  have hp := hC ((A : ℝ) * n) (hnC.trans hAn)
  rw [← Nat.cast_mul, Nat.floor_natCast] at hp
  rw [← Nat.cast_mul] at hlog hlog_pos
  rw [← Nat.primesLE_card_eq_primeCounting] at hp
  have hmul := (le_div_iff₀ hlog_pos).mp hp
  have hsmall : (2 * (K : ℝ) + 1) * (Nat.primesLE (A * n)).card ≤ n := by
    have hp0 : (0 : ℝ) ≤ (Nat.primesLE (A * n)).card := by positivity
    have hh := mul_le_mul_of_nonneg_left hlog.le hp0
    have hcoeff : 0 < (A : ℝ) * (Real.log 4 + 1) := by positivity
    apply le_of_mul_le_mul_right _ hcoeff
    push_cast at hh hmul
    dsimp [L] at hh
    nlinarith only [hh, hmul]
  refine ⟨n, by exact_mod_cast hnB, ?_⟩
  exact_mod_cast (show (K : ℝ) * ((Nat.primesLE (A * n)).card + 1) < n by
    have hp0 : (0 : ℝ) ≤ (Nat.primesLE (A * n)).card := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ K by positivity) hp0])

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocksOddCount.lean

/-!
# Odd square-product block counts

A maximal independent separated family is tested against linear functionals
on squareclasses augmented by count parity. Adjacent block products in a
small collection of test positions force the character on the entries of
one consecutive block to be constant. At odd lengths, testing also at a
fixed multiple detects any prescribed squareclass.
-/

open Finset

namespace UlasDisjointSquareBlocks

abbrev Augmented (X : ℕ) := Squareclass X × ZMod 2

private def blockVector (X length a : ℕ) : Augmented X :=
  (squareclass X (blockProduct length a), 1)

private def character {X : ℕ} (f : Augmented X →ₗ[ZMod 2] ZMod 2) (n : ℕ) : ZMod 2 :=
  f (squareclass X n, 0)

private theorem character_mul {X a b : ℕ} (f : Augmented X →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    character f (a * b) = character f a + character f b := by
  rw [character, squareclass_mul ha hb]
  exact f.map_add (squareclass X a, 0) (squareclass X b, 0)

private theorem character_block {X : ℕ} (f : Augmented X →ₗ[ZMod 2] ZMod 2)
    (length a : ℕ) :
    character f (blockProduct length a) = ∑ i ∈ range length, character f (a + i + 1) := by
  induction length with
  | zero =>
      simp only [character, blockProduct, range_zero, prod_empty, squareclass_one, sum_empty]
      exact f.map_zero
  | succ length ih =>
      have h : blockProduct (length + 1) a = blockProduct length a * (a + length + 1) :=
        prod_range_succ _ _
      rw [h, character_mul f (blockProduct_ne_zero _ _) (by omega), ih, sum_range_succ]

private theorem character_adjacent {X length a : ℕ} (f : Augmented X →ₗ[ZMod 2] ZMod 2)
    (h : character f (blockProduct length a) = character f (blockProduct length (a + 1))) :
    character f (a + 1) = character f (a + length + 1) := by
  have h₁ : blockProduct (length + 1) a = blockProduct length a * (a + length + 1) :=
    prod_range_succ _ _
  have h₂ : blockProduct (length + 1) a = (a + 1) * blockProduct length (a + 1) := by
    unfold blockProduct
    rw [prod_range_succ']
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro i _
    congr 1; omega
  have heq := congrArg (character f) (h₁.symm.trans h₂)
  rw [character_mul f (blockProduct_ne_zero _ _) (by omega),
    character_mul f (by omega) (blockProduct_ne_zero _ _), h, add_comm] at heq
  exact (add_right_cancel heq).symm

private abbrev Test (length : ℕ) := Unit ⊕ (Fin length × Bool)

private def testStart (length m : ℕ) : Test length → ℕ
  | .inl _ => m - 1
  | .inr (i, b) => length * (m + i.val) - if b then 0 else 1

private theorem constant_on_test {X length m : ℕ} (hl : 0 < length) (hm : 0 < m)
    (f : Augmented X →ₗ[ZMod 2] ZMod 2) (c : ZMod 2)
    (h : ∀ i, character f (blockProduct length (testStart length m i)) = c) :
    c = (length : ZMod 2) * character f m := by
  have hadj (i : ℕ) (hi : i < length) :
      character f (m + i) = character f (m + (i + 1)) := by
    have h₀ : 0 < length * (m + i) := Nat.mul_pos hl (by omega)
    have ha := h (.inr (⟨i, hi⟩, false))
    have hb := h (.inr (⟨i, hi⟩, true))
    simp only [testStart, Bool.false_eq_true, ite_false, ite_true, Nat.sub_zero] at ha hb
    have ha' : length * (m + i) - 1 + 1 = length * (m + i) := by omega
    have hs := character_adjacent f (a := length * (m + i) - 1)
      (ha.trans (by rw [ha']; exact hb.symm))
    rw [ha', show length * (m + i) - 1 + length + 1 = length * (m + i) + length by omega,
      ← Nat.mul_succ] at hs
    rw [character_mul f (by omega) (by omega), character_mul f (by omega) (by omega)] at hs
    exact add_left_cancel hs
  have hconst (i : ℕ) (hi : i < length) : character f (m + i) = character f m := by
    induction i with
    | zero => simp
    | succ i ih => exact (hadj i (by omega)).symm.trans (ih (by omega))
  have hbase := h (.inl ())
  rw [testStart, character_block] at hbase
  rw [← hbase]
  calc
    (∑ i ∈ range length, character f (m - 1 + i + 1)) =
        ∑ _i ∈ range length, character f m := by
      apply sum_congr rfl
      intro i hi
      rw [show m - 1 + i + 1 = m + i by omega]
      exact hconst i (mem_range.mp hi)
    _ = (length : ZMod 2) * character f m := by simp [nsmul_eq_mul]

private abbrev ScaledTest (length : ℕ) := Bool × Test length

private def scaledStart (length D T : ℕ) (i : ScaledTest length) (k : ℕ) : ℕ :=
  testStart length ((if i.1 then D else 1) * (T + 2 + k)) i.2

private theorem scaledStart_injective {length D T : ℕ} (hl : 0 < length) (hD : 0 < D)
    (i : ScaledTest length) : Function.Injective (scaledStart length D T i) := by
  apply StrictMono.injective
  intro a b hab
  have hm : 0 < (if i.1 then D else 1) := by split <;> omega
  have hpos : 0 < (if i.1 then D else 1) * (T + 2 + a) := Nat.mul_pos hm (by omega)
  have hlt : (if i.1 then D else 1) * (T + 2 + a) <
      (if i.1 then D else 1) * (T + 2 + b) := Nat.mul_lt_mul_of_pos_left (by omega) hm
  unfold scaledStart testStart
  rcases i.2 with _ | ⟨j, e⟩ <;> dsimp only
  · omega
  · have hp : 0 < length * ((if i.1 then D else 1) * (T + 2 + a) + j.val) :=
      Nat.mul_pos hl (by omega)
    have hlt' := Nat.mul_lt_mul_of_pos_left
      (show (if i.1 then D else 1) * (T + 2 + a) + j.val <
        (if i.1 then D else 1) * (T + 2 + b) + j.val by omega) hl
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.sub_zero] <;> omega

private theorem scaledStart_bounds {length D T n : ℕ} (hl : 0 < length) (hD : 0 < D)
    (hT : T + 2 ≤ n) (hn : length ≤ n) (i : ScaledTest length) {k : ℕ} (hk : k < n) :
    T + 1 ≤ scaledStart length D T i k ∧
      scaledStart length D T i k + length ≤ (4 * (D + 1) * (length + 1)) * n := by
  have hm : 0 < (if i.1 then D else 1) := by split <;> omega
  have hm' : (if i.1 then D else 1) ≤ D := by split <;> omega
  have hlow : T + 2 + k ≤ (if i.1 then D else 1) * (T + 2 + k) :=
    Nat.le_mul_of_pos_left _ hm
  have hhigh : (if i.1 then D else 1) * (T + 2 + k) ≤ D * (2 * n) :=
    Nat.mul_le_mul hm' (by omega)
  unfold scaledStart testStart
  rcases i.2 with _ | ⟨j, e⟩ <;> dsimp only
  · constructor
    · omega
    · have h' : D * (2 * n) + length ≤ 4 * (D + 1) * (length + 1) * n := by nlinarith
      omega
  · have hlow' : (if i.1 then D else 1) * (T + 2 + k) + j.val ≤
        length * ((if i.1 then D else 1) * (T + 2 + k) + j.val) :=
      Nat.le_mul_of_pos_left _ hl
    have hhigh' : length * ((if i.1 then D else 1) * (T + 2 + k) + j.val) ≤
        length * (D * (2 * n) + n) := Nat.mul_le_mul_left _ (by have := j.isLt; omega)
    have he : (if e then 0 else 1 : ℕ) ≤ 1 := by cases e <;> decide
    have h' : length * (D * (2 * n) + n) + length ≤
        4 * (D + 1) * (length + 1) * n := by nlinarith
    omega

private theorem exists_avoiding_tests {ι : Type*} [Fintype ι]
    (start : ι → ℕ → ℕ) (hinj : ∀ i, Function.Injective (start i))
    (bad : Finset ℕ) {n : ℕ} (h : Fintype.card ι * bad.card < n) :
    ∃ k < n, ∀ i, start i k ∉ bad := by
  classical
  let badInputs (i : ι) := (range n).filter (fun k => start i k ∈ bad)
  have hcard i : (badInputs i).card ≤ bad.card :=
    card_le_card_of_injOn (start i) (fun _ hk => (mem_filter.mp hk).2) (hinj i).injOn
  have hbound : (univ.biUnion badInputs).card ≤ Fintype.card ι * bad.card := by
    simpa using card_biUnion_le_card_mul univ badInputs bad.card (fun i _ => hcard i)
  obtain ⟨k, hk, hnot⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion badInputs).card < (range n).card by simpa using hbound.trans_lt h)
  exact ⟨k, mem_range.mp hk, fun i hi =>
    hnot (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hk, hi⟩⟩)⟩

private def nearStarts (length : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.biUnion fun a => (range (2 * length + 1)).image (fun i => a - length + i)

private theorem nearStarts_card (length : ℕ) (s : Finset ℕ) :
    (nearStarts length s).card ≤ s.card * (2 * length + 1) :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (by simp)

private theorem separated_insert_of_not_near {length b : ℕ} {s : Finset ℕ}
    (hl : 0 < length) (hs : Separated length s) (hb : b ∉ nearStarts length s) :
    b ∉ s ∧ Separated length (insert b s) := by
  have hgap (a : ℕ) (ha : a ∈ s) : a + length ≤ b ∨ b + length ≤ a := by
    by_contra! h
    apply hb
    refine mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨b - (a - length), ?_, ?_⟩⟩
    · exact mem_range.mpr (by omega)
    · omega
  refine ⟨fun h => by have := hgap b h; omega, ?_⟩
  intro x hx y hy hxy
  rcases mem_insert.mp hx with hx | hx
  · rcases mem_insert.mp hy with hy | hy
    · omega
    · have := hgap y hy
      omega
  · rcases mem_insert.mp hy with hy | hy
    · have := hgap x hx
      omega
    · exact hs x hx y hy hxy

set_option maxHeartbeats 600000 in
/-- A target that is detected by the local tests belongs to the span of a
separated family in a bounded tail. -/
private theorem exists_augmented_sum {length D T : ℕ} (hl : 0 < length) (hD : 0 < D)
    (d : ℕ) (p : ZMod 2)
    (hdetect : ∀ (X m : ℕ) (f : Augmented X →ₗ[ZMod 2] ZMod 2), 0 < m →
      f (squareclass X d, p) ≠ 0 →
      ∃ i : ScaledTest length,
        f (blockVector X length (testStart length ((if i.1 then D else 1) * m) i.2)) ≠ 0) :
    ∃ X ≥ d, ∃ s : Finset ℕ, Separated length s ∧
      (∀ a ∈ s, T + 1 ≤ a ∧ a + length ≤ X) ∧
      ∑ a ∈ s, blockVector X length a = (squareclass X d, p) := by
  classical
  let A := 4 * (D + 1) * (length + 1)
  let K := Fintype.card (ScaledTest length) * (2 * length + 1)
  obtain ⟨n, hn, hbudget⟩ := exists_prime_budget A K (max d (max (T + 2) length)) (by
    dsimp [A]
    positivity)
  let X := A * n
  let v := blockVector X length
  let admissible (s : Finset ℕ) : Prop := Separated length s ∧
    (∀ a ∈ s, T + 1 ≤ a ∧ a + length ≤ X) ∧ LinearIndepOn (ZMod 2) v (s : Set ℕ)
  let candidates := (range (X + 1)).powerset.filter admissible
  have hempty : ∅ ∈ candidates := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset _), ?_, ?_, ?_⟩
    · exact fun a ha => (notMem_empty a ha).elim
    · exact fun a ha => (notMem_empty a ha).elim
    · rw [coe_empty]
      exact linearIndepOn_empty _ _
  obtain ⟨s, hs, hmax⟩ := exists_max_image candidates Finset.card ⟨∅, hempty⟩
  have hs' := (mem_filter.mp hs).2
  have hsize : s.card ≤ (Nat.primesLE X).card + 1 := by
    have h := hs'.2.2.fintype_card_le_finrank
    rw [Module.finrank_prod, CommSemiring.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at h
    have he : Fintype.card (s : Set ℕ) = s.card := Fintype.card_coe s
    rwa [he] at h
  have hspan : (squareclass X d, p) ∈ Submodule.span (ZMod 2) (v '' (s : Set ℕ)) := by
    by_contra hnot
    obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hsmall : Fintype.card (ScaledTest length) * (nearStarts length s).card < n := by
      calc
        _ ≤ Fintype.card (ScaledTest length) * (s.card * (2 * length + 1)) :=
          Nat.mul_le_mul_left _ (nearStarts_card length s)
        _ = K * s.card := by dsimp [K]; ring
        _ ≤ K * ((Nat.primesLE X).card + 1) := Nat.mul_le_mul_left _ hsize
        _ < n := hbudget
    obtain ⟨k, hk, hfree⟩ := exists_avoiding_tests (scaledStart length D T)
      (scaledStart_injective hl hD) (nearStarts length s) hsmall
    obtain ⟨i, hi⟩ := hdetect X (T + 2 + k) f (by omega) hf
    let b := scaledStart length D T i k
    have hbv : f (v b) ≠ 0 := hi
    obtain ⟨hb, hsep⟩ := separated_insert_of_not_near hl hs'.1 (hfree i)
    have hT : T + 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hlength : length ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hb' : T + 1 ≤ b ∧ b + length ≤ X := scaledStart_bounds hl hD hT hlength i hk
    have hnspan : v b ∉ Submodule.span (ZMod 2) (v '' (s : Set ℕ)) := by
      intro hmem
      apply hbv
      have hm := Submodule.mem_map_of_mem (f := f) hmem
      rwa [hker, Submodule.mem_bot] at hm
    have hnew : insert b s ∈ candidates := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_, hsep, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_range.mpr (by omega)
        · exact (mem_powerset.mp (mem_filter.mp hs).1) ha
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hb'
        · exact hs'.2.1 a ha
      · rw [coe_insert]
        exact (linearIndepOn_insert (K := ZMod 2) (f := v)
          (show b ∉ (s : Set ℕ) from hb)).mpr ⟨hs'.2.2, hnspan⟩
    have := hmax _ hnew
    rw [card_insert_of_notMem hb] at this
    omega
  obtain ⟨t, ht, hsum⟩ := exists_subset_sum_of_mem_span hspan
  refine ⟨X, ?_, t, ?_, fun a ha => hs'.2.1 a (ht ha), hsum⟩
  · exact (by omega : d ≤ n).trans (Nat.le_mul_of_pos_left _ (by dsimp [A]; positivity))
  · exact fun a ha b hb hab => hs'.1 a (ht ha) b (ht hb) hab

private theorem character_eq_of_blockVector_zero {X length a : ℕ}
    {f : Augmented X →ₗ[ZMod 2] ZMod 2} (hf : f (blockVector X length a) = 0) :
    character f (blockProduct length a) = f (0, 1) := by
  have hs := f.map_add (squareclass X (blockProduct length a), 0) (0, 1)
  rw [show ((squareclass X (blockProduct length a), 0) + (0, 1) : Augmented X) =
    blockVector X length a by simp [blockVector]] at hs
  change f (blockVector X length a) =
    character f (blockProduct length a) + f (0, 1) at hs
  rw [hf] at hs
  exact (eq_neg_of_add_eq_zero_left hs.symm).trans (ZMod.neg_eq_self_mod_two _)

private theorem sum_blockVector_fst {X length : ℕ} {s : Finset ℕ} :
    (∑ a ∈ s, blockVector X length a).1 =
      ∑ a ∈ s, squareclass X (blockProduct length a) := by
  exact map_sum (LinearMap.fst (ZMod 2) (Squareclass X) (ZMod 2)) (blockVector X length) s

private theorem sum_blockVector_snd {X length : ℕ} {s : Finset ℕ} :
    (∑ a ∈ s, blockVector X length a).2 = (s.card : ZMod 2) := by
  calc
    _ = ∑ _a ∈ s, (1 : ZMod 2) :=
      map_sum (LinearMap.snd (ZMod 2) (Squareclass X) (ZMod 2)) (blockVector X length) s
    _ = _ := by simp

/-- Every tail contains an odd number of disjoint blocks with square product. -/
theorem exists_odd_count_above {length : ℕ} (hl : 0 < length) (T : ℕ) :
    ∃ count, CountAbove length T count ∧ Odd count := by
  rcases Nat.even_or_odd length with he | ho
  · obtain ⟨X, _, s, hsep, htail, hsum⟩ :=
      exists_augmented_sum (D := 1) (T := T) hl Nat.one_pos 1 1 (by
        intro X m f hm hf
        by_contra! hall
        have hc := constant_on_test hl hm f (f (0, 1)) (fun i =>
          character_eq_of_blockVector_zero (by simpa using hall (false, i)))
        rw [he.natCast_zmod_two, zero_mul] at hc
        exact hf (by simpa [squareclass] using hc))
    have hparity := congrArg Prod.snd hsum
    rw [sum_blockVector_snd] at hparity
    refine ⟨s.card, ⟨s, rfl, ⟨fun a ha => by have := (htail a ha).1; omega,
      hsep, ?_⟩, fun a ha => by have := (htail a ha).1; omega⟩,
      ZMod.natCast_eq_one_iff_odd.mp hparity⟩
    exact (isSquare_prod_blocks_iff s id (fun a ha => (htail a ha).2)).mpr
      (sum_blockVector_fst.symm.trans (by simpa using congrArg Prod.fst hsum))
  · let a := T + 1
    let d := blockProduct length a
    have hd : 0 < d := Nat.pos_of_ne_zero (blockProduct_ne_zero _ _)
    obtain ⟨X, hXd, s, hsep, htail, hsum⟩ :=
      exists_augmented_sum (D := d) (T := a + length) hl hd d 0 (by
        intro X m f hm hf
        by_contra! hall
        have h₁ := constant_on_test hl hm f (f (0, 1)) (fun i =>
          character_eq_of_blockVector_zero (by simpa using hall (false, i)))
        have h₂ := constant_on_test hl (Nat.mul_pos hd hm) f (f (0, 1)) (fun i =>
          character_eq_of_blockVector_zero (hall (true, i)))
        have hcast : (length : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr ho
        rw [hcast, one_mul] at h₁ h₂
        rw [character_mul f (by omega) (by omega), ← h₁] at h₂
        exact hf (add_eq_right.mp h₂.symm))
    have ha : a ∉ s := fun h => by have := (htail a h).1; omega
    have haX : a + length ≤ X := by
      have had : a + length ≤ d := by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : length ≠ 0)
        change a + (l + 1) ≤ blockProduct (l + 1) a
        rw [show blockProduct (l + 1) a = blockProduct l a * (a + l + 1) from prod_range_succ _ _]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (blockProduct_ne_zero _ _))
      exact had.trans hXd
    have hinsert : ∀ b ∈ insert a s, b + length ≤ X := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact haX
      · exact (htail b hb).2
    refine ⟨(insert a s).card, ⟨insert a s, rfl, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · dsimp [a]; omega
      · have := (htail b hb).1; omega
    · intro b hb c hc hbc
      rcases mem_insert.mp hb with rfl | hb <;> rcases mem_insert.mp hc with rfl | hc
      · omega
      · have := (htail c hc).1; omega
      · have := (htail b hb).1; omega
      · exact hsep b hb c hc hbc
    · apply (isSquare_prod_blocks_iff (insert a s) id hinsert).mpr
      simp only [id_eq]
      rw [sum_insert ha, ← sum_blockVector_fst, hsum]
      ext j
      exact ZModModule.add_self (squareclass X d j)
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · dsimp [a]; omega
      · have := (htail b hb).1; dsimp [a] at *; omega
    · have hparity := congrArg Prod.snd hsum
      rw [sum_blockVector_snd] at hparity
      apply ZMod.natCast_eq_one_iff_odd.mp
      rw [card_insert_of_notMem ha, Nat.cast_add, hparity, zero_add, Nat.cast_one]

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocksOddPrime.lean

/-!
# Block counts avoiding an odd prime

Choose a basis from the binary columns. Every column outside that basis
gives a zero-sum subset consisting of itself and part of the basis. If an
odd prime divided every zero-sum cardinality, the basis parts would give
an orthogonal family with nonzero self-pairings over the odd prime field.
-/

open Finset

namespace UlasDisjointSquareBlocks

private theorem inter_cast_eq_zero {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module (ZMod 2) V] {q : ℕ} (hq : Odd q)
    (v : ι → V) (h : ∀ t : Finset ι, (∑ i ∈ t, v i) = 0 → q ∣ t.card)
    {s t : Finset ι} (hs : ∑ i ∈ s, v i = 0) (ht : ∑ i ∈ t, v i = 0) :
    ((s ∩ t).card : ZMod q) = 0 := by
  have hdis : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_sdiff] at ha hb
    exact hb.2 ha.1
  have h₁ : (∑ i ∈ s \ t, v i) + (∑ i ∈ s ∩ t, v i) = 0 := by
    rw [← show s \ (s ∩ t) = s \ t by ext i; simp, sum_sdiff inter_subset_left, hs]
  have h₂ : (∑ i ∈ t \ s, v i) + (∑ i ∈ s ∩ t, v i) = 0 := by
    rw [inter_comm, ← show t \ (t ∩ s) = t \ s by ext i; simp,
      sum_sdiff inter_subset_left, ht]
  have hu : ∑ i ∈ (s \ t) ∪ (t \ s), v i = 0 := by
    rw [sum_union hdis, eq_neg_of_add_eq_zero_left h₁, eq_neg_of_add_eq_zero_left h₂,
      ← neg_add, ZModModule.add_self, neg_zero]
  have hcard₁ : (s \ t).card + (s ∩ t).card = s.card := by
    rw [← show s \ (s ∩ t) = s \ t by ext i; simp]
    exact card_sdiff_add_card_eq_card inter_subset_left
  have hcard₂ : (t \ s).card + (s ∩ t).card = t.card := by
    rw [inter_comm, ← show t \ (t ∩ s) = t \ s by ext i; simp]
    exact card_sdiff_add_card_eq_card inter_subset_left
  have hs' := (ZMod.natCast_eq_zero_iff _ _).mpr (h s hs)
  have ht' := (ZMod.natCast_eq_zero_iff _ _).mpr (h t ht)
  have hu' := (ZMod.natCast_eq_zero_iff _ _).mpr (h _ hu)
  rw [card_union_of_disjoint hdis, Nat.cast_add] at hu'
  rw [← hcard₁, Nat.cast_add] at hs'
  rw [← hcard₂, Nat.cast_add] at ht'
  apply (ZMod.add_self_eq_zero_iff_eq_zero hq).mp
  linear_combination hs' + ht' - hu'

set_option maxHeartbeats 700000 in
private theorem exists_zero_sum_odd_prime_avoiding {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℕ} (hq : q.Prime) (hq₂ : q ≠ 2) (v : ι → κ → ZMod 2)
    (hlarge : 2 * Fintype.card κ < Fintype.card ι) :
    ∃ t : Finset ι, (∑ i ∈ t, v i) = 0 ∧ ¬q ∣ t.card := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  by_contra! hall
  obtain ⟨bSet, _, _, hspan, hind⟩ := exists_linearIndepOn_extension (K := ZMod 2) (v := v)
    (linearIndepOn_empty (ZMod 2) v)
    (Set.empty_subset (Set.univ : Set ι))
  let b := bSet.toFinite.toFinset
  have hbSet : (b : Set ι) = bSet := Set.Finite.coe_toFinset _
  have hbcard : b.card ≤ Fintype.card κ := by
    have hi : LinearIndepOn (ZMod 2) v (b : Set ι) := by rw [hbSet]; exact hind
    have h := hi.fintype_card_le_finrank
    have he : Fintype.card (b : Set ι) = b.card := Fintype.card_coe b
    simpa only [Module.finrank_fintype_fun_eq_card, he] using h
  let outside := Finset.univ \ b
  have hrow (j : outside) : ∃ t ⊆ b, ∑ i ∈ t, v i = v j := by
    apply exists_subset_sum_of_mem_span
    rw [hbSet]
    exact hspan ⟨j, Set.mem_univ _, rfl⟩
  choose u hus hsum using hrow
  have hout (i : outside) : (i : ι) ∉ b := (mem_sdiff.mp i.prop).2
  let part (i : outside) : Finset ι := insert i.val (u i)
  have hsum0 (i : outside) : ∑ j ∈ part i, v j = 0 := by
    dsimp only [part]
    rw [sum_insert (fun hi => hout i (hus i hi)), hsum]
    exact ZModModule.add_self _
  have hdiag (i : outside) : ((u i).card : ZMod q) ≠ 0 := by
    have hi := (ZMod.natCast_eq_zero_iff _ _).mpr (hall (part i) (hsum0 i))
    dsimp only [part] at hi
    rw [card_insert_of_notMem (fun hi => hout i (hus i hi)), Nat.cast_add,
      Nat.cast_one] at hi
    intro hz
    simp [hz] at hi
  have hoff (i j : outside) (hij : i ≠ j) : ((u i ∩ u j).card : ZMod q) = 0 := by
    have h := inter_cast_eq_zero (hq.odd_of_ne_two hq₂) v hall (hsum0 i) (hsum0 j)
    have heq : part i ∩ part j = u i ∩ u j := by
      have hij' : (i : ι) ≠ j := fun he => hij (Subtype.ext he)
      ext a
      simp only [part, mem_inter, mem_insert]
      constructor
      · rintro ⟨hi, hj⟩
        rcases hi with rfl | hi
        · rcases hj with hj | hj
          · exact (hij' hj).elim
          · exact (hout i (hus j hj)).elim
        · rcases hj with rfl | hj
          · exact (hout j (hus i hi)).elim
          · exact ⟨hi, hj⟩
      · exact fun h => ⟨Or.inr h.1, Or.inr h.2⟩
    rwa [heq] at h
  let w (i : outside) (a : ι) : ZMod q := if a ∈ u i then 1 else 0
  have hdot (i j : outside) :
      (∑ a : b, w i a * w j a) = ((u i ∩ u j).card : ZMod q) := by
    rw [sum_coe_sort b (fun a => w i a * w j a)]
    calc
      (∑ a ∈ b, w i a * w j a) = ∑ a ∈ b, if a ∈ u i ∩ u j then 1 else 0 := by
        apply sum_congr rfl
        intro a _
        simp only [w, mem_inter]
        split_ifs <;> simp_all
      _ = _ := by
        rw [← sum_filter]
        have hfilter : b.filter (fun a => a ∈ u i ∩ u j) = u i ∩ u j :=
          by
            ext a
            exact ⟨fun ha => (mem_filter.mp ha).2,
              fun ha => mem_filter.mpr ⟨hus i (mem_inter.mp ha).1, ha⟩⟩
        rw [hfilter]
        simp
  have hlinear : LinearIndependent (ZMod q) (fun (i : outside) (a : b) => w i a) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heq := congrArg (fun f : b → ZMod q => ∑ a, f a * w i a) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      sum_const_zero] at heq
    simp_rw [sum_mul, mul_assoc] at heq
    rw [sum_comm] at heq
    simp_rw [← mul_sum, hdot] at heq
    rw [sum_eq_single i (fun j _ hj => by rw [hoff j i hj, mul_zero])
      (fun hi => (hi (mem_univ _)).elim), inter_self] at heq
    exact (mul_eq_zero.mp heq).resolve_right (hdiag i)
  have hdim := hlinear.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hdim
  have hsplit : outside.card + b.card = Fintype.card ι := by
    simpa [outside] using card_sdiff_add_card_eq_card (subset_univ b)
  omega

/-- Every sufficiently long finite tail of candidate blocks contains a
square-product subcollection whose count avoids the prescribed odd prime. -/
theorem exists_odd_prime_avoiding_count_above {length q : ℕ} (hl : 0 < length)
    (hq : q.Prime) (hq₂ : q ≠ 2) (T : ℕ) :
    ∃ count, CountAbove length T count ∧ ¬q ∣ count := by
  classical
  obtain ⟨n, hn, hbudget⟩ := exists_prime_budget (length + 1) 2 (T + 1) (by omega)
  let X := (length + 1) * n
  let start (i : Fin n) := T + 1 + length * i.val
  have hstart (i : Fin n) : start i + length ≤ X := by
    have hi : i.val + 1 ≤ n := i.isLt
    have hm := Nat.mul_le_mul_left length hi
    simp only [Nat.mul_add, Nat.mul_one] at hm
    dsimp [start, X]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hinj : Function.Injective start := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hl (by simpa [start] using h)
  obtain ⟨s, hsum, havoid⟩ := exists_zero_sum_odd_prime_avoiding hq hq₂
    (fun i => squareclass X (blockProduct length (start i))) (by
      simp only [Fintype.card_fin, Fintype.card_coe]
      dsimp [X]
      omega)
  let t := s.map ⟨start, hinj⟩
  have hmem (a : ℕ) : a ∈ t ↔ ∃ i ∈ s, start i = a := mem_map
  refine ⟨s.card, ⟨t, card_map _, ⟨?_, ?_, ?_⟩, ?_⟩, havoid⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := (hmem a).mp ha
    dsimp [start]
    omega
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := (hmem a).mp ha
    obtain ⟨j, _, rfl⟩ := (hmem b).mp hb
    have hij : i.val < j.val := by
      by_contra! h
      exact (not_le_of_gt hab) (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    have hmul := Nat.mul_le_mul_left length (show i.val + 1 ≤ j.val by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    dsimp [start]
    omega
  · rw [show (∏ a ∈ t, blockProduct length a) = ∏ i ∈ s, blockProduct length (start i) from
      prod_map _ _ _]
    exact (isSquare_prod_blocks_iff s start (fun i _ => hstart i)).mpr hsum
  · intro a ha
    obtain ⟨i, _, rfl⟩ := (hmem a).mp ha
    dsimp [start]
    omega

end UlasDisjointSquareBlocks
-- from Conjectures.UlasDisjointSquareBlocks.lean

/-!
# Ulas's disjoint-block square-product conjecture

The affine construction and the prime-avoiding tail counts imply infinitely
many collections at every sufficiently large count for each positive length.
-/

namespace UlasDisjointSquareBlocks

/-- Infinitely many actual collections for every positive multiple of a
single positive count, uniformly for every positive block length. -/
theorem infinite_solutions_at_all_positive_multiples (length : ℕ) (hlength : 0 < length) :
    ∃ count : ℕ, 0 < count ∧
      ∀ k : ℕ, 0 < k → (solutions length (k * count)).Infinite := by
  obtain ⟨count, hcount, hrep⟩ := exists_positive_repeatable_count length hlength
  exact ⟨count, hcount, fun k hk => (hrep.mul k).infinite (Nat.mul_pos hk hcount)⟩

/-- With the affine construction discharged, only prime avoidance in tails
remains as a hypothesis of the all-sufficiently-large-count conclusion. -/
theorem eventual_infinite_of_prime_avoiding_tails {length : ℕ} (hlength : 0 < length)
    (havoid : ∀ q : ℕ, q.Prime → ∀ T : ℕ,
      ∃ count : ℕ, CountAbove length T count ∧ ¬q ∣ count) :
    EventuallyInfinite length := by
  obtain ⟨modulus, hmodulus, hrep⟩ := exists_positive_repeatable_count length hlength
  exact eventual_infinite_of_repeatable_and_prime_avoidance hmodulus hrep
    (fun q hq _ T => havoid q hq T)

/-- For each positive common length, all sufficiently large fixed block
counts admit infinitely many pairwise disjoint square-product collections. -/
theorem eventual_infinite (length : ℕ) (hlength : 0 < length) : EventuallyInfinite length := by
  apply eventual_infinite_of_prime_avoiding_tails hlength
  intro q hq T
  by_cases hq₂ : q = 2
  · subst q
    obtain ⟨count, hc, ho⟩ := exists_odd_count_above hlength T
    exact ⟨count, hc, fun hd => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)⟩
  · exact exists_odd_prime_avoiding_count_above hlength hq hq₂ T

/-- Conjecture 4 from Ulas (2005), with length fixed before the threshold. -/
theorem ulasConjecture : UlasConjecture := by
  intro length hlength
  exact eventual_infinite length (by omega)

end UlasDisjointSquareBlocks

theorem solution (length : ℕ) (hl : 2 ≤ length) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      Set.Infinite {S : Finset ℕ | S.card = r ∧ Prove2MeDisjointSquareBlocks.DisjointBlocks length S ∧
        IsSquare (∏ a ∈ S, Prove2MeDisjointSquareBlocks.blockProduct length a)} := by
  obtain ⟨R, hR⟩ := UlasDisjointSquareBlocks.eventual_infinite length (by omega)
  refine ⟨R, fun r hr => (hR r hr).mono ?_⟩
  rintro S ⟨hcard, hpos, hsep, hsq⟩
  have hprod : ∀ a, Prove2MeDisjointSquareBlocks.blockProduct length a =
      UlasDisjointSquareBlocks.blockProduct length a := by
    intro a
    unfold Prove2MeDisjointSquareBlocks.blockProduct Prove2MeDisjointSquareBlocks.block
      UlasDisjointSquareBlocks.blockProduct
    have hI : Finset.Icc (a + 1) (a + length) =
        (Finset.range length).map ⟨fun i => a + i + 1, fun i j h => by simp only at h; omega⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x - a - 1, by omega, show a + (x - a - 1) + 1 = x by omega⟩
      · rintro ⟨i, hi, hx⟩
        change a + i + 1 = x at hx
        constructor <;> omega
    rw [hI, Finset.prod_map]
    rfl
  refine ⟨hcard, ?_, by simp only [hprod]; exact hsq⟩
  intro a ha b hb hab
  unfold Prove2MeDisjointSquareBlocks.block
  rw [Finset.disjoint_left]
  intro x hxa hxb
  simp only [Finset.mem_Icc] at hxa hxb
  rcases lt_or_gt_of_ne hab with h | h
  · have := hsep a ha b hb h; omega
  · have := hsep b hb a ha h; omega
