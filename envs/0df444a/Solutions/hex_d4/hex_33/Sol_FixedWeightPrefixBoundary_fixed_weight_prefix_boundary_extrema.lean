-- Prove2me | solution 1 for FixedWeightPrefixBoundary.fixed_weight_prefix_boundary_extrema
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T20:03:53.817405+00:00
-- url     : https://prove2.me/submissions/c2566c5e-56f1-4fb0-a9e0-993064855da9

import Definitions.hex_c8.hex_4e.Def_T69P04PrefixExtrema
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

namespace FixedWeightPrefixBoundary

/-- Taking distinct prefixes cannot increase the cardinality of the word set. -/
 theorem prefixSet_card_le (n i : ℕ) (S : Finset (BitWord n)) :
    (prefixSet S i).card ≤ S.card := by
  unfold prefixSet
  exact Finset.card_image_le

/-- The boundary count is bounded by the total number of represented internal
prefixes, plus the root contribution. -/
theorem boundaryCount_le_prefix_sum_add_one (n : ℕ) (S : Finset (BitWord n)) :
    boundaryCount S ≤ (∑ i : Fin n, (prefixSet S i.val).card) + 1 := by
  unfold boundaryCount
  omega

/-- A family of `k` words has at most `k` distinct prefixes at any level. -/
theorem prefixSet_card_le_fixed_weight (n k i : ℕ) (S : Finset (BitWord n))
    (hS : S ∈ legalSets n k) :
    (prefixSet S i).card ≤ k := by
  change S.card = k at hS
  rw [← hS]
  exact prefixSet_card_le n i S

theorem wordPrefix_eq_ofFn {n i : ℕ} (h : i ≤ n) (w : BitWord n) :
    wordPrefix i w = List.ofFn (fun j : Fin i => w ⟨j.val, lt_of_lt_of_le j.isLt h⟩) := by
  apply List.ext_get
  · simp [wordPrefix, Nat.min_eq_left h]
  · intro j hj₁ hj₂
    simp [wordPrefix]

theorem prefixSet_card_le_two_pow (n i : ℕ) (S : Finset (BitWord n)) (hi : i ≤ n) :
    (prefixSet S i).card ≤ 2 ^ i := by
  classical
  let f : BitWord i → List Bool := List.ofFn
  have hsubset : prefixSet S i ⊆ (Finset.univ : Finset (BitWord i)).image f := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨fun j => w ⟨j.val, lt_of_lt_of_le j.isLt hi⟩, ?_, ?_⟩
    · exact Finset.mem_univ _
    · exact (wordPrefix_eq_ofFn hi w).symm
  calc
    (prefixSet S i).card ≤ ((Finset.univ : Finset (BitWord i)).image f).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.univ : Finset (BitWord i)).card := Finset.card_image_le
    _ = 2 ^ i := by simp [BitWord, Fintype.card_fun]

theorem boundaryCount_upper_bound (n k : ℕ) (S : Finset (BitWord n))
    (hS : S ∈ legalSets n k) :
    boundaryCount S ≤ (∑ i : Fin n, min (2 ^ i.val) k) + 1 - k := by
  have hsum : (∑ i : Fin n, (prefixSet S i.val).card) ≤
      ∑ i : Fin n, min (2 ^ i.val) k := by
    apply Finset.sum_le_sum
    intro i _
    exact le_min (prefixSet_card_le_two_pow n i.val S (Nat.le_of_lt i.isLt))
      (prefixSet_card_le_fixed_weight n k i.val S hS)
  change S.card = k at hS
  unfold boundaryCount
  rw [hS]
  exact Nat.sub_le_sub_right (Nat.add_le_add_right hsum 1) k

/-- Read the least significant bits first; integer prefixes then enumerate
all available binary prefixes as evenly as possible. -/
def lowBitWord (n t : ℕ) : BitWord n := fun i => t.testBit i.val

def lowBitPrefix (i t : ℕ) : List Bool := List.ofFn (lowBitWord i t)

theorem lowBitWord_injective_below (n a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (heq : lowBitWord n a = lowBitWord n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun heq ⟨i, hi⟩
  · have hn : n ≤ i := by omega
    have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hn
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hp),
      Nat.testBit_eq_false_of_lt (hb.trans_le hp)]

theorem lowBitPrefix_mod (i t : ℕ) :
    lowBitPrefix i (t % 2 ^ i) = lowBitPrefix i t := by
  unfold lowBitPrefix
  apply congrArg List.ofFn
  funext j
  simp [lowBitWord, Nat.testBit_mod_two_pow, j.isLt]

theorem lowBitPrefix_injective_below (i a b : ℕ)
    (ha : a < 2 ^ i) (hb : b < 2 ^ i)
    (h : lowBitPrefix i a = lowBitPrefix i b) : a = b := by
  apply lowBitWord_injective_below i a b ha hb
  apply List.ofFn_injective
  exact h

theorem lowBitPrefix_range_image (i k : ℕ) :
    (Finset.range k).image (lowBitPrefix i) =
      (Finset.range (min k (2 ^ i))).image (lowBitPrefix i) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have ht' : t < k := Finset.mem_range.mp ht
    have hpow : 0 < 2 ^ i := Nat.two_pow_pos i
    have hrk : t % (2 ^ i) < k := lt_of_le_of_lt (Nat.mod_le _ _) ht'
    have hrp : t % (2 ^ i) < 2 ^ i := Nat.mod_lt _ hpow
    refine Finset.mem_image.mpr ⟨t % (2 ^ i), ?_, lowBitPrefix_mod i t⟩
    exact Finset.mem_range.mpr (lt_min hrk hrp)
  · intro hp
    obtain ⟨t, ht, htp⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨t, ?_, htp⟩
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) (min_le_left _ _))

theorem lowBitPrefix_range_card (i k : ℕ) :
    ((Finset.range k).image (lowBitPrefix i)).card = min (2 ^ i) k := by
  classical
  rw [lowBitPrefix_range_image]
  rw [Finset.card_image_of_injOn]
  · simp [min_comm]
  · intro a ha b hb hab
    apply lowBitPrefix_injective_below i a b
    · exact lt_of_lt_of_le (Finset.mem_range.mp ha) (min_le_right _ _)
    · exact lt_of_lt_of_le (Finset.mem_range.mp hb) (min_le_right _ _)
    · exact hab

def evenlyDistributedWords (n k : ℕ) : Finset (BitWord n) :=
  (Finset.range k).image (lowBitWord n)

theorem evenlyDistributedWords_card (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (evenlyDistributedWords n k).card = k := by
  classical
  unfold evenlyDistributedWords
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    exact lowBitWord_injective_below n a b
      (lt_of_lt_of_le (Finset.mem_range.mp ha) hk)
      (lt_of_lt_of_le (Finset.mem_range.mp hb) hk) hab

theorem evenlyDistributedWords_prefix_card (n k i : ℕ) (hi : i ≤ n) :
    (prefixSet (evenlyDistributedWords n k) i).card = min (2 ^ i) k := by
  classical
  have hf : (fun t => wordPrefix i (lowBitWord n t)) = lowBitPrefix i := by
    funext t
    rw [wordPrefix_eq_ofFn hi]
    rfl
  unfold prefixSet evenlyDistributedWords
  rw [Finset.image_image]
  change ((Finset.range k).image (fun t => wordPrefix i (lowBitWord n t))).card = _
  rw [hf]
  exact lowBitPrefix_range_card i k

theorem upper_bound_attained (n k : ℕ) (hk : k ≤ 2 ^ n) :
    ∃ S ∈ legalSets n k,
      boundaryCount S = (∑ i : Fin n, min (2 ^ i.val) k) + 1 - k := by
  refine ⟨evenlyDistributedWords n k, evenlyDistributedWords_card n k hk, ?_⟩
  unfold boundaryCount
  rw [evenlyDistributedWords_card n k hk]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact evenlyDistributedWords_prefix_card n k i.val (Nat.le_of_lt i.isLt)

private def popAcc : ℕ → ℕ → ℕ :=
  Nat.binaryRec id (fun b _ f x => f (x + b.toNat))

theorem popAcc_bit (b : Bool) (n x : ℕ) :
    popAcc (Nat.bit b n) x = popAcc n (x + b.toNat) := by
  unfold popAcc
  rw [Nat.binaryRec_eq]
  left
  funext x
  simp

theorem popAcc_zero (x : ℕ) : popAcc 0 x = x := by
  simp [popAcc]

theorem popAcc_add (n x : ℕ) : popAcc n x = x + popAcc n 0 := by
  induction n using Nat.binaryRec generalizing x with
  | zero => simp [popAcc_zero]
  | bit b n ih =>
    rw [popAcc_bit, popAcc_bit]
    rw [ih (x + b.toNat), ih (0 + b.toNat)]
    omega

theorem popcount_bit (b : Bool) (n : ℕ) :
    binaryPopcount (Nat.bit b n) = binaryPopcount n + b.toNat := by
  change popAcc (Nat.bit b n) 0 = popAcc n 0 + b.toNat
  rw [popAcc_bit, popAcc_add]
  omega

theorem popcount_div_two (n : ℕ) :
    binaryPopcount n + 2 * (n / 2) = n + binaryPopcount (n / 2) := by
  have hp := popcount_bit n.bodd n.div2
  rw [Nat.bit_bodd_div2, Nat.div2_val] at hp
  have hn := Nat.bit_bodd_div2 n
  rw [Nat.bit_val, Nat.div2_val] at hn
  omega

theorem popcount_quotient_sum (t n : ℕ) :
    binaryPopcount t + (∑ j ∈ Finset.range n, t / 2 ^ (j + 1)) + t / 2 ^ n =
      t + binaryPopcount (t / 2 ^ n) := by
  induction n with
  | zero => simp [Nat.add_comm]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hp := popcount_div_two (t / 2 ^ n)
    have hd : (t / 2 ^ n) / 2 = t / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hd] at hp
    omega

#print axioms popcount_quotient_sum
#print axioms popcount_bit
noncomputable section

def suffixWord {n i : ℕ} (hi : i ≤ n) (w : BitWord n) : BitWord (n - i) :=
  fun j => w ⟨i + j.val, by omega⟩

theorem prefix_suffix_injective {n i : ℕ} (hi : i ≤ n) :
    Function.Injective (fun w : BitWord n => (wordPrefix i w, suffixWord hi w)) := by
  intro w w' heq
  have hp : (fun j : Fin i => w ⟨j.val, lt_of_lt_of_le j.isLt hi⟩) =
      (fun j : Fin i => w' ⟨j.val, lt_of_lt_of_le j.isLt hi⟩) := by
    apply List.ofFn_injective
    simpa only [wordPrefix_eq_ofFn hi] using congrArg Prod.fst heq
  have hs : suffixWord hi w = suffixWord hi w' := congrArg Prod.snd heq
  funext j
  by_cases hj : j.val < i
  · exact congrFun hp ⟨j.val, hj⟩
  · have hr := congrFun hs ⟨j.val - i, by omega⟩
    simpa [suffixWord, Nat.add_sub_of_le (Nat.le_of_not_gt hj)] using hr

theorem prefix_card_fiber_bound (n i : ℕ) (hi : i ≤ n) (S : Finset (BitWord n)) :
    S.card ≤ (prefixSet S i).card * 2 ^ (n - i) := by
  let f : BitWord n → List Bool × BitWord (n - i) :=
    fun w => (wordPrefix i w, suffixWord hi w)
  let target : Finset (List Bool × BitWord (n - i)) :=
    prefixSet S i ×ˢ Finset.univ
  have hm : Set.MapsTo f S target := by
    intro w hw
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, Finset.mem_univ _⟩
  have hi' : Set.InjOn f S := (prefix_suffix_injective hi).injOn
  have hc := Finset.card_le_card_of_injOn f hm hi'
  simpa [target, Finset.card_product, BitWord, Fintype.card_fun] using hc

theorem prefix_card_lower_bound (n k : ℕ) (S : Finset (BitWord n))
    (hk : 1 ≤ k) (hS : S ∈ legalSets n k) (i : Fin n) :
    1 + (k - 1) / 2 ^ (n - i.val) ≤ (prefixSet S i.val).card := by
  have hc := prefix_card_fiber_bound n i.val (Nat.le_of_lt i.isLt) S
  change S.card = k at hS
  rw [hS] at hc
  have hp : 0 < 2 ^ (n - i.val) := Nat.pow_pos (by decide)
  have hlt : k - 1 < (prefixSet S i.val).card * 2 ^ (n - i.val) := by omega
  have hd := (Nat.div_lt_iff_lt_mul hp).2 hlt
  omega

theorem quotient_sum_reversed (t n : ℕ) :
    (∑ i : Fin n, t / 2 ^ (n - i.val)) =
      ∑ j ∈ Finset.range n, t / 2 ^ (j + 1) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => t / 2 ^ (j + 1)) n]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  congr 2
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

theorem boundaryCount_lower_bound (n k : ℕ) (S : Finset (BitWord n))
    (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n) (hS : S ∈ legalSets n k) :
    n - binaryPopcount (k - 1) ≤ boundaryCount S := by
  have hs : (∑ i : Fin n, (1 + (k - 1) / 2 ^ (n - i.val))) ≤
      ∑ i : Fin n, (prefixSet S i.val).card := by
    apply Finset.sum_le_sum
    intro i _
    exact prefix_card_lower_bound n k S hk hS i
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hs
  rw [quotient_sum_reversed] at hs
  change n + (∑ j ∈ Finset.range n, (k - 1) / 2 ^ (j + 1)) ≤
    ∑ i : Fin n, (prefixSet S i.val).card at hs
  have hz : (k - 1) / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
  have hp := popcount_quotient_sum (k - 1) n
  rw [hz] at hp
  have hzero : binaryPopcount 0 = 0 := rfl
  rw [hzero] at hp
  change S.card = k at hS
  unfold boundaryCount
  rw [hS]
  omega

#print axioms boundaryCount_lower_bound
#print axioms prefix_card_fiber_bound
def highBitWord (n t : ℕ) : BitWord n := fun i => t.testBit i.rev.val

def highBitPrefix (i t : ℕ) : List Bool := List.ofFn (highBitWord i t)

theorem highBitWord_injective_below (n a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : highBitWord n a = highBitWord n b) : a = b := by
  apply lowBitWord_injective_below n a b ha hb
  funext j
  have hj := congrFun h j.rev
  simpa [highBitWord, lowBitWord, Fin.rev_rev] using hj

theorem highBitPrefix_injective_below (i a b : ℕ) (ha : a < 2 ^ i) (hb : b < 2 ^ i)
    (h : highBitPrefix i a = highBitPrefix i b) : a = b := by
  apply highBitWord_injective_below i a b ha hb
  exact List.ofFn_injective h

theorem highBitWord_prefix (n i t : ℕ) (hi : i ≤ n) :
    wordPrefix i (highBitWord n t) = highBitPrefix i (t / 2 ^ (n - i)) := by
  rw [wordPrefix_eq_ofFn hi]
  unfold highBitPrefix
  apply congrArg List.ofFn
  funext j
  simp only [highBitWord, Fin.val_rev]
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  congr 1
  omega

theorem quotients_range (k d : ℕ) (hk : 1 ≤ k) (hd : 0 < d) :
    (Finset.range k).image (fun t => t / d) = Finset.range (1 + (k - 1) / d) := by
  ext q
  constructor
  · intro hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_range.mpr
    have ht' : t ≤ k - 1 := by have := Finset.mem_range.mp ht; omega
    have hm : t / d ≤ (k - 1) / d := Nat.div_le_div_right ht'
    omega
  · intro hq
    have hq' : q ≤ (k - 1) / d := by have := Finset.mem_range.mp hq; omega
    refine Finset.mem_image.mpr ⟨q * d, ?_, ?_⟩
    · apply Finset.mem_range.mpr
      have hm := Nat.mul_le_of_le_div d q (k - 1) hq'
      omega
    · exact Nat.mul_div_cancel q hd

def initialWords (n k : ℕ) : Finset (BitWord n) :=
  (Finset.range k).image (highBitWord n)

theorem initialWords_card (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (initialWords n k).card = k := by
  unfold initialWords
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    exact highBitWord_injective_below n a b
      (lt_of_lt_of_le (Finset.mem_range.mp ha) hk)
      (lt_of_lt_of_le (Finset.mem_range.mp hb) hk) hab

theorem initialWords_prefix_card (n k i : ℕ) (hi : i ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n) :
    (prefixSet (initialWords n k) i).card = 1 + (k - 1) / 2 ^ (n - i) := by
  have hprod : 2 ^ i * 2 ^ (n - i) = 2 ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hbound : (k - 1) / 2 ^ (n - i) < 2 ^ i :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [hprod]; omega)
  unfold prefixSet initialWords
  rw [Finset.image_image]
  change ((Finset.range k).image (fun t => wordPrefix i (highBitWord n t))).card = _
  simp_rw [highBitWord_prefix n i _ hi]
  change ((Finset.range k).image
    (highBitPrefix i ∘ fun t => t / 2 ^ (n - i))).card = _
  rw [← Finset.image_image, quotients_range k _ hk (Nat.two_pow_pos _)]
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    apply highBitPrefix_injective_below i a b
    · have := Finset.mem_range.mp ha
      omega
    · have := Finset.mem_range.mp hb
      omega
    · exact hab

theorem lower_bound_attained (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n) :
    ∃ S ∈ legalSets n k, boundaryCount S = n - binaryPopcount (k - 1) := by
  refine ⟨initialWords n k, initialWords_card n k hkn, ?_⟩
  unfold boundaryCount
  rw [initialWords_card n k hkn]
  have hs : (∑ i : Fin n, (prefixSet (initialWords n k) i.val).card) =
      n + ∑ j ∈ Finset.range n, (k - 1) / 2 ^ (j + 1) := by
    simp_rw [initialWords_prefix_card n k _ (Nat.le_of_lt (Fin.isLt _)) hk hkn]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    change n + _ = n + _
    rw [quotient_sum_reversed]
  rw [hs]
  have hz : (k - 1) / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
  have hp := popcount_quotient_sum (k - 1) n
  rw [hz] at hp
  have hzero : binaryPopcount 0 = 0 := rfl
  rw [hzero] at hp
  omega

#print axioms lower_bound_attained
#print axioms highBitWord_prefix
#print axioms quotients_range
end

end FixedWeightPrefixBoundary

#print axioms FixedWeightPrefixBoundary.prefixSet_card_le
#print axioms FixedWeightPrefixBoundary.boundaryCount_le_prefix_sum_add_one
#print axioms FixedWeightPrefixBoundary.prefixSet_card_le_fixed_weight
#print axioms FixedWeightPrefixBoundary.boundaryCount_upper_bound
#print axioms FixedWeightPrefixBoundary.upper_bound_attained

theorem solution (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n) :
    let family := FixedWeightPrefixBoundary.legalSets n k
    let lower := n - FixedWeightPrefixBoundary.binaryPopcount (k - 1)
    let upper := (∑ i : Fin n, min (2 ^ i.val) k) + 1 - k
    (∀ S ∈ family,
      lower ≤ FixedWeightPrefixBoundary.boundaryCount S ∧
        FixedWeightPrefixBoundary.boundaryCount S ≤ upper) ∧
    (∃ S ∈ family, FixedWeightPrefixBoundary.boundaryCount S = lower) ∧
    (∃ S ∈ family, FixedWeightPrefixBoundary.boundaryCount S = upper) := by
  refine ⟨?_, FixedWeightPrefixBoundary.lower_bound_attained n k hk hkn,
    FixedWeightPrefixBoundary.upper_bound_attained n k hkn⟩
  intro S hS
  exact ⟨FixedWeightPrefixBoundary.boundaryCount_lower_bound n k S hk hkn hS,
    FixedWeightPrefixBoundary.boundaryCount_upper_bound n k S hS⟩

#print axioms solution
