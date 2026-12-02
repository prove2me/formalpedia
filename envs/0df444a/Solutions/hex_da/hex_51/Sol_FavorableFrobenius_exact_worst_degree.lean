-- Prove2me | solution 1 for FavorableFrobenius.exact_worst_degree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T10:35:54.432427+00:00
-- url     : https://prove2.me/submissions/8528f71c-3cb8-443d-a875-e07accd22c2a

import Definitions.hex_13.hex_fc.Def_T69P06FavorableDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Definitions of the finite zero-output filtration
noncomputable section

open scoped BigOperators

namespace FrobeniusZeroOutputExactDegreeFiltration

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev GateVector (n : ℕ) := Fin n → Poly n
abbrev Exponent (n : ℕ) := Fin n → ℕ

/-- Finite ordered binary formulas represent unrestricted-size DAGs after unfolding;
this unfolding preserves the recursively defined ordinary syntax degree. -/
inductive Gate (n : ℕ) where
  | const (c : F2)
  | variable (i : Fin n)
  | add (left right : Gate n)
  | mul (left right : Gate n)
  deriving Repr

/-- The formal output together with its ordered Frobenius gate vector. -/
def gatePair {n : ℕ} : Gate n → Poly n × GateVector n
  | .const c => (MvPolynomial.C c, fun _ => 0)
  | .variable i => (MvPolynomial.X i, fun j => if j = i then 1 else 0)
  | .add a b =>
      let (p, u) := gatePair a
      let (q, v) := gatePair b
      (p + q, fun i => u i + v i)
  | .mul a b =>
      let (p, u) := gatePair a
      let (q, v) := gatePair b
      (p * q, fun i => q ^ 2 * u i + p * v i)

def syntaxDegree {n : ℕ} : Gate n → ℕ
  | .const _ => 0
  | .variable _ => 1
  | .add a b => max (syntaxDegree a) (syntaxDegree b)
  | .mul a b => syntaxDegree a + syntaxDegree b

def booleanGenerator {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i) ^ 2 + MvPolynomial.X i

def exponentMonomial {n : ℕ} (β : Exponent n) : Poly n :=
  ∏ i : Fin n, (MvPolynomial.X i) ^ β i

def mu {n : ℕ} (β : Exponent n) : ℕ :=
  ∑ i : Fin n, (β i + 1) / 2

/-- The signed index convention makes the filtration at a negative level exactly {0}. -/
def inFiltration {n : ℕ} (r : ℤ) (p : Poly n) : Prop :=
  if r < 0 then p = 0 else
    ∀ β ∈ p.support, (mu β : ℤ) ≤ r

def unitVector {n : ℕ} (i : Fin n) : GateVector n :=
  fun j => if j = i then 1 else 0

def commutatorVector {n : ℕ} (i j : Fin n) : GateVector n :=
  fun k => booleanGenerator j * unitVector i k + booleanGenerator i * unitVector j k

def zeroOutputGenerated {n : ℕ} (d : ℕ) (u : GateVector n) : Prop :=
  ∃ g : Gate n, (gatePair g).1 = 0 ∧ (gatePair g).2 = u ∧ syntaxDegree g ≤ d

def zeroOutputFiltration {n : ℕ} (d : ℕ) (u : GateVector n) : Prop :=
  (∀ i, inFiltration ((d : ℤ) - 1) (u i)) ∧
    (∑ i : Fin n, booleanGenerator i * u i) = 0

def zeroOutputMonomialSpan {n : ℕ} (d : ℕ) (u : GateVector n) : Prop :=
  u ∈ Submodule.span F2
    {v : GateVector n | ∃ (i j : Fin n) (β : Exponent n),
      i.val < j.val ∧ mu β + 2 ≤ d ∧
      v = fun k => exponentMonomial β * commutatorVector i j k}

/-- Exact zero-output filtration theorem, including the specified monomial
pair-commutator span and its equivalent kernel/filtration characterization. -/
def ExactZeroOutputSpace : Prop :=
  ∀ (n d : ℕ) (u : GateVector n),
    (zeroOutputGenerated d u ↔ zeroOutputMonomialSpan d u) ∧
      (zeroOutputMonomialSpan d u ↔ zeroOutputFiltration d u)

/-- Complete pair criterion: bounded degree and the Frobenius identity are sufficient
as well as necessary, with the exact coordinatewise filtration. -/
def ExactPairCriterion : Prop :=
  ∀ (n d : ℕ) (f : Poly n) (u : GateVector n),
    (∃ g : Gate n, (gatePair g).1 = f ∧ (gatePair g).2 = u ∧ syntaxDegree g ≤ d) ↔
      (MvPolynomial.totalDegree f ≤ d ∧
       (∀ i, inFiltration ((d : ℤ) - 1) (u i)) ∧
       (∑ i : Fin n, booleanGenerator i * u i) = f ^ 2 + f)

def FullStatement : Prop := ExactZeroOutputSpace ∧ ExactPairCriterion

end FrobeniusZeroOutputExactDegreeFiltration

-- Char-two gate invariant
open scoped BigOperators

namespace FavorableFrobenius

/-- The gate vector always satisfies the Frobenius/Boolean-ideal identity. -/
theorem gatePair_boolean_identity {n : ℕ} (g : Gate n) :
    (∑ i : Fin n, booleanGenerator i * (gatePair g).2 i) =
      (gatePair g).1 ^ 2 + (gatePair g).1 := by
  induction g with
  | const c =>
      simp only [gatePair, mul_zero, Finset.sum_const_zero]
      change 0 = (MvPolynomial.C c) ^ 2 + MvPolynomial.C c
      have hc : c ^ 2 + c = 0 := by fin_cases c <;> decide
      rw [← map_pow, ← map_add, hc]
      simp
  | «variable» j =>
      simp [gatePair, booleanGenerator]
  | add a b ha hb =>
      simp only [gatePair]
      calc
        (∑ i : Fin n,
            booleanGenerator i *
              ((gatePair a).2 i + (gatePair b).2 i)) =
            (∑ i : Fin n, booleanGenerator i * (gatePair a).2 i) +
              (∑ i : Fin n, booleanGenerator i * (gatePair b).2 i) := by
                calc
                  _ = ∑ i : Fin n,
                        (booleanGenerator i * (gatePair a).2 i +
                          booleanGenerator i * (gatePair b).2 i) := by
                            apply Finset.sum_congr rfl
                            intro i _
                            ring
                  _ = _ := Finset.sum_add_distrib
        _ = ((gatePair a).1 ^ 2 + (gatePair a).1) +
              ((gatePair b).1 ^ 2 + (gatePair b).1) := by rw [ha, hb]
        _ = ((gatePair a).1 + (gatePair b).1) ^ 2 +
              ((gatePair a).1 + (gatePair b).1) := by
                ring_nf
                have htwo : (2 : Poly n) = 0 := by
                  change MvPolynomial.C (2 : F2) = 0
                  rw [show (2 : F2) = 0 by decide]
                  simp
                rw [mul_assoc, htwo]
                simp
  | mul a b ha hb =>
      simp only [gatePair]
      calc
        (∑ i : Fin n,
            booleanGenerator i *
              ((gatePair b).1 ^ 2 * (gatePair a).2 i +
                (gatePair a).1 * (gatePair b).2 i)) =
            (gatePair b).1 ^ 2 *
                (∑ i : Fin n, booleanGenerator i * (gatePair a).2 i) +
              (gatePair a).1 *
                (∑ i : Fin n, booleanGenerator i * (gatePair b).2 i) := by
                  calc
                    _ = ∑ i : Fin n,
                          ((gatePair b).1 ^ 2 *
                              (booleanGenerator i * (gatePair a).2 i) +
                            (gatePair a).1 *
                              (booleanGenerator i * (gatePair b).2 i)) := by
                                apply Finset.sum_congr rfl
                                intro i _
                                ring
                    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum,
                      Finset.mul_sum]
        _ = (gatePair b).1 ^ 2 *
                ((gatePair a).1 ^ 2 + (gatePair a).1) +
              (gatePair a).1 *
                ((gatePair b).1 ^ 2 + (gatePair b).1) := by rw [ha, hb]
        _ = ((gatePair a).1 * (gatePair b).1) ^ 2 +
              (gatePair a).1 * (gatePair b).1 := by
                ring_nf
                have htwo : (2 : Poly n) = 0 := by
                  change MvPolynomial.C (2 : F2) = 0
                  rw [show (2 : F2) = 0 by decide]
                  simp
                rw [mul_assoc, htwo]
                simp


end FavorableFrobenius

-- FiltrationLibrary
-- Source module: FiltrationSupport
noncomputable section
open scoped BigOperators
namespace FrobeniusZeroOutputExactDegreeFiltration

abbrev Index (n : ℕ) := Fin n →₀ ℕ

def expDegree {n : ℕ} (m : Index n) : ℕ := ∑ i : Fin n, m i
abbrev indexMu {n : ℕ} (m : Index n) : ℕ := mu m

theorem expDegree_apply {n : ℕ} (m : Index n) : expDegree m = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

@[simp] theorem expDegree_add {n : ℕ} (a b : Index n) :
    expDegree (a + b) = expDegree a + expDegree b := by
  simp [expDegree, Finsupp.add_apply, Finset.sum_add_distrib]

@[simp] theorem expDegree_single {n : ℕ} (i : Fin n) (k : ℕ) :
    expDegree (Finsupp.single i k) = k := by
  rw [expDegree_apply, Finsupp.sum_single_index (by simp)]

theorem expDegree_le_totalDegree {n : ℕ} {p : Poly n} {m : Index n} (hm : m ∈ p.support) :
    expDegree m ≤ p.totalDegree := by
  rw [expDegree_apply]
  exact MvPolynomial.le_totalDegree hm

theorem muIndex_le_degree {n : ℕ} (a : Index n) : indexMu a ≤ expDegree a := by
  apply Finset.sum_le_sum
  intro i _
  change (a i + 1) / 2 ≤ a i
  omega

theorem muIndex_add_le {n : ℕ} (a b : Index n) : indexMu (a + b) ≤ indexMu a + indexMu b := by
  unfold indexMu mu
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finsupp.add_apply]
  omega

theorem muIndex_add_double {n : ℕ} (a b : Index n) :
    indexMu (a + (2 : ℕ) • b) = indexMu a + expDegree b := by
  unfold indexMu mu expDegree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  omega

theorem muIndex_add_single_two {n : ℕ} (a : Index n) (i : Fin n) :
    indexMu (a + Finsupp.single i 2) = indexMu a + 1 := by
  have he : Finsupp.single i (2 : ℕ) = (2 : ℕ) • Finsupp.single i (1 : ℕ) := by
    ext j
    by_cases h : j = i <;> simp [Finsupp.single_apply, h, nsmul_eq_mul]
  rw [he, muIndex_add_double, expDegree_single]

theorem muIndex_add_single_one_le {n : ℕ} (a : Index n) (i : Fin n) :
    indexMu (a + Finsupp.single i 1) ≤ indexMu a + 1 :=
  (muIndex_add_le _ _).trans (Nat.add_le_add_left
    ((muIndex_le_degree _).trans_eq (expDegree_single i 1)) _)

def SupportBound {n : ℕ} (d : ℕ) (p : Poly n) : Prop := ∀ m ∈ p.support, indexMu m + 1 ≤ d

theorem supportBound_filtration {n d : ℕ} {p : Poly n} :
    SupportBound d p ↔ inFiltration ((d : ℤ) - 1) p := by
  by_cases hd : d = 0
  · subst d
    simp only [inFiltration, Int.ofNat_zero, zero_sub, neg_lt_zero, Int.zero_lt_one, if_true]
    constructor
    · intro h
      ext m
      have hm : m ∉ p.support := fun hm => by have ht := h m hm; omega
      exact (MvPolynomial.notMem_support_iff.mp hm).trans (MvPolynomial.coeff_zero m).symm
    · rintro rfl m hm
      simp at hm
  · have hnon : ¬(d : ℤ) - 1 < 0 := by omega
    simp only [SupportBound, inFiltration, if_neg hnon, indexMu]
    constructor <;> intro h m hm <;> have ht := h m hm <;> omega

theorem bounded_add {n d : ℕ} {p q : Poly n} (hp : SupportBound d p) (hq : SupportBound d q) :
    SupportBound d (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  · exact hp m hm
  · exact hq m hm

theorem f2_sq (c : F2) : c ^ 2 = c := by
  fin_cases c
  · change (0 : ZMod 2) ^ 2 = 0
    simp
  · change (1 : ZMod 2) ^ 2 = 1
    simp

private theorem square_expand {n : ℕ} (p : Poly n) : MvPolynomial.expand 2 p = p ^ 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine MvPolynomial.induction_on (motive := fun q => MvPolynomial.expand 2 q = q ^ 2) p ?_ ?_ ?_
  · intro c
    rw [MvPolynomial.expand_C, ← map_pow, f2_sq]
  · intro a b ha hb
    rw [map_add, ha, hb, add_pow_char _ _ 2]
  · intro a i ha
    rw [map_mul, ha, MvPolynomial.expand_X, mul_pow]

theorem bounded_mul {n d D : ℕ} {p v : Poly n} (hp : p.totalDegree ≤ D)
    (hv : SupportBound d v) : SupportBound (D + d) (p * v) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p v hm)
  have q1 := muIndex_add_le a b
  have q2 := (muIndex_le_degree a).trans ((expDegree_le_totalDegree ha).trans hp)
  have q3 := hv b hb
  omega

theorem bounded_square_mul {n d D : ℕ} {p v : Poly n} (hp : p.totalDegree ≤ D)
    (hv : SupportBound d v) : SupportBound (D + d) (p ^ 2 * v) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (p ^ 2) v hm)
  rw [← square_expand] at ha
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (MvPolynomial.support_expand_subset p ha)
  rw [add_comm ((2 : ℕ) • c), muIndex_add_double]
  have q1 := (expDegree_le_totalDegree hc).trans hp
  have q2 := hv b hb
  omega

theorem bounded_mono {n d e : ℕ} {p : Poly n} (h : d ≤ e) (hp : SupportBound d p) :
    SupportBound e p := fun m hm => (hp m hm).trans h

theorem bounded_monomial {n d : ℕ} {m : Index n} (hm : indexMu m + 1 ≤ d) :
    SupportBound d (MvPolynomial.monomial m (1 : F2)) := by
  intro x hx
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hx
  exact hx ▸ hm

end FrobeniusZeroOutputExactDegreeFiltration

-- Source module: FiltrationNecessary
open scoped BigOperators

namespace FrobeniusZeroOutputExactDegreeFiltration

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The Boolean-generator sum of the ordered gate vector is the Frobenius
coboundary of the formal output. -/
theorem gatePair_boolean_sum {n : ℕ} (g : Gate n) :
    (∑ i : Fin n, booleanGenerator i * (gatePair g).2 i) =
      (gatePair g).1 ^ 2 + (gatePair g).1 := by
  induction g with
  | const c =>
      simp [gatePair, ← map_pow, f2_sq, CharTwo.add_self_eq_zero]
  | «variable» i =>
      simp [gatePair, booleanGenerator, Finset.sum_ite_eq']
  | add a b ha hb =>
      simp only [gatePair]
      calc
        _ = (∑ i, booleanGenerator i * (gatePair a).2 i) +
            (∑ i, booleanGenerator i * (gatePair b).2 i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => mul_add _ _ _)
        _ = _ := by rw [ha, hb, add_pow_char _ _ 2]; ring
  | mul a b ha hb =>
      simp only [gatePair]
      let p := (gatePair a).1
      let q := (gatePair b).1
      calc
        _ = q ^ 2 * (∑ i, booleanGenerator i * (gatePair a).2 i) +
            p * (∑ i, booleanGenerator i * (gatePair b).2 i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (p * q) ^ 2 + p * q + (p * q ^ 2 + p * q ^ 2) := by
          rw [ha, hb]
          change q ^ 2 * (p ^ 2 + p) + p * (q ^ 2 + q) = _
          ring
        _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]


/-- The formal-output component of a gate is always bounded by its
recursive syntax degree. -/
theorem gatePair_output_degree_le {n : ℕ} (g : Gate n) :
    MvPolynomial.totalDegree (gatePair g).1 ≤ syntaxDegree g := by
  induction g with
  | const c =>
      simp [gatePair, syntaxDegree]
  | «variable» i =>
      simp [gatePair, syntaxDegree]
  | add a b ha hb =>
      simp only [gatePair, syntaxDegree]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (ha.trans (Nat.le_max_left _ _)) (hb.trans (Nat.le_max_right _ _)))
  | mul a b ha hb =>
      simp only [gatePair, syntaxDegree]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha hb)

theorem gatePair_support {n : ℕ} (g : Gate n) (i : Fin n) :
    SupportBound (syntaxDegree g) ((gatePair g).2 i) := by
  induction g with
  | const c => simp [SupportBound, gatePair]
  | «variable» j =>
    by_cases hij : i = j
    · subst i
      simp only [gatePair, if_pos rfl, syntaxDegree]
      simpa using (bounded_monomial (n := n) (m := 0) (by simp [mu]))
    · simp [SupportBound, gatePair, hij]
  | add a b ha hb =>
    exact bounded_add (bounded_mono (Nat.le_max_left _ _) ha)
      (bounded_mono (Nat.le_max_right _ _) hb)
  | mul a b ha hb =>
    apply bounded_add
    · change SupportBound (syntaxDegree a + syntaxDegree b) _
      rw [Nat.add_comm]
      exact bounded_square_mul (gatePair_output_degree_le b) ha
    · exact bounded_mul (gatePair_output_degree_le a) hb

end FrobeniusZeroOutputExactDegreeFiltration

-- Source module: FiltrationGate
noncomputable section

open scoped BigOperators

namespace FrobeniusZeroOutputExactDegreeFiltration

/-- The gate-level commutator has zero formal output and the required ordered
    gate vector. -/
def commutatorGate {n : ℕ} (i j : Fin n) : Gate n :=
  .add (.mul (.variable i) (.variable j)) (.mul (.variable j) (.variable i))

theorem commutatorGate_spec {n : ℕ} (i j : Fin n) :
    (gatePair (commutatorGate i j)).1 = 0 ∧
    (gatePair (commutatorGate i j)).2 = commutatorVector i j ∧
    syntaxDegree (commutatorGate i j) = 2 := by
  constructor
  · simp only [commutatorGate, gatePair]
    rw [mul_comm (MvPolynomial.X j) (MvPolynomial.X i), CharTwo.add_self_eq_zero]
  constructor
  · funext k
    simp only [commutatorGate, gatePair, commutatorVector, unitVector, booleanGenerator]
    ring
  · simp [commutatorGate, syntaxDegree]

/-- Left multiplication by a variable preserves zero output and multiplies its
    vector by that variable. -/
theorem zeroGate_mul_variable_left {n : ℕ} (g : Gate n)
    (hg : (gatePair g).1 = 0) (i : Fin n) :
    (gatePair (.mul (.variable i) g)).1 = 0 ∧
    (gatePair (.mul (.variable i) g)).2 = fun k => MvPolynomial.X i * (gatePair g).2 k := by
  constructor
  · simp [gatePair, hg]
  · funext k
    simp [gatePair, hg]

/-- Right multiplication by a variable contributes its square to the vector. -/
theorem zeroGate_mul_variable_right {n : ℕ} (g : Gate n)
    (hg : (gatePair g).1 = 0) (i : Fin n) :
    (gatePair (.mul g (.variable i))).1 = 0 ∧
    (gatePair (.mul g (.variable i))).2 = fun k => (MvPolynomial.X i)^2 * (gatePair g).2 k := by
  constructor
  · simp [gatePair, hg]
  · funext k
    simp [gatePair, hg]

/-- Gate scaling implements the F₂ scalar action on the ordered vector. -/
theorem zeroGate_scale {n : ℕ} (g : Gate n)
    (hg : (gatePair g).1 = 0) (c : F2) :
    (gatePair (.mul (.const c) g)).1 = 0 ∧
    (gatePair (.mul (.const c) g)).2 = fun k => c • (gatePair g).2 k := by
  constructor
  · simp [gatePair, hg]
  · funext k
    simp only [gatePair, hg, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
    rw [Algebra.smul_def]
    rfl

private def squareScale {n : ℕ} (g : Gate n) (i : Fin n) : ℕ → Gate n
  | 0 => g
  | k + 1 => .mul (squareScale g i k) (.variable i)

private theorem squareScale_spec {n : ℕ} (g : Gate n) (hg : (gatePair g).1 = 0)
    (i : Fin n) (k : ℕ) :
    (gatePair (squareScale g i k)).1 = 0 ∧
      (gatePair (squareScale g i k)).2 =
        (fun j => (MvPolynomial.X i : Poly n) ^ (2 * k) * (gatePair g).2 j) ∧
      syntaxDegree (squareScale g i k) = syntaxDegree g + k := by
  induction k with
  | zero => simp [squareScale, hg]
  | succ k ih =>
    have step := zeroGate_mul_variable_right (squareScale g i k) ih.1 i
    refine ⟨step.1, ?_, ?_⟩
    · change (gatePair (.mul (squareScale g i k) (.variable i))).2 = _
      rw [step.2, ih.2.1]
      funext j
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    · simp [squareScale, syntaxDegree, ih.2.2, Nat.add_assoc]

private theorem exists_powerScale {n : ℕ} (g : Gate n) (hg : (gatePair g).1 = 0)
    (i : Fin n) (t : ℕ) :
    ∃ G : Gate n, (gatePair G).1 = 0 ∧
      (gatePair G).2 = (fun j => (MvPolynomial.X i : Poly n) ^ t * (gatePair g).2 j) ∧
      syntaxDegree G = syntaxDegree g + (t + 1) / 2 := by
  let h := squareScale g i (t / 2)
  have hh := squareScale_spec g hg i (t / 2)
  by_cases he : t % 2 = 0
  · have he' : 2 * (t / 2) = t := by omega
    have hh' : (t + 1) / 2 = t / 2 := by omega
    exact ⟨h, hh.1, by rw [← he']; exact hh.2.1, by rw [hh']; exact hh.2.2⟩
  · have he' : 1 + 2 * (t / 2) = t := by omega
    have hh' : (t + 1) / 2 = t / 2 + 1 := by omega
    have step := zeroGate_mul_variable_left h hh.1 i
    refine ⟨.mul (.variable i) h, step.1, ?_, ?_⟩
    · rw [step.2, hh.2.1]
      funext j
      have hp : (MvPolynomial.X i : Poly n) * (MvPolynomial.X i) ^ (2 * (t / 2)) =
          (MvPolynomial.X i) ^ t := by
        calc
          _ = (MvPolynomial.X i : Poly n) ^ (1 + 2 * (t / 2)) := by rw [pow_add, pow_one]
          _ = _ := congrArg (fun k : ℕ => (MvPolynomial.X i : Poly n) ^ k) he'
      rw [← mul_assoc, hp]
    · change 1 + syntaxDegree (squareScale g i (t / 2)) = _
      rw [hh.2.2, hh']
      omega

private theorem exists_finsetScale {n : ℕ} (g : Gate n) (hg : (gatePair g).1 = 0)
    (β : Exponent n) (s : Finset (Fin n)) :
    ∃ G : Gate n, (gatePair G).1 = 0 ∧
      (gatePair G).2 =
        (fun j => (∏ i ∈ s, (MvPolynomial.X i : Poly n) ^ β i) * (gatePair g).2 j) ∧
      syntaxDegree G = syntaxDegree g + ∑ i ∈ s, (β i + 1) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G, hG, hEq, hD⟩ := ih
    obtain ⟨Q, hQ, hOut, hQD⟩ := exists_powerScale G hG i (β i)
    refine ⟨Q, hQ, ?_, ?_⟩
    · rw [hOut, hEq, Finset.prod_insert hi]
      funext j
      exact (mul_assoc _ _ _).symm
    · rw [hQD, hD, Finset.sum_insert hi]
      omega

/-- A generator in the specified monomial span is itself generated by a
    degree-budgeted zero-output formula. -/
theorem zeroOutputMonomial_generated {n d : ℕ} {u : GateVector n}
    (h : ∃ (i j : Fin n) (β : Exponent n), i.val < j.val ∧ mu β + 2 ≤ d ∧
      u = fun k => exponentMonomial β * commutatorVector i j k) :
    zeroOutputGenerated d u := by
  rcases h with ⟨i, j, β, hij, hbudget, rfl⟩
  have hb := commutatorGate_spec i j
  obtain ⟨G, hG, hOut, hD⟩ := exists_finsetScale (commutatorGate i j) hb.1 β Finset.univ
  refine ⟨G, hG, ?_, ?_⟩
  · rw [hOut, hb.2.1]
    rfl
  · rw [hD, hb.2.2, ← mu]
    omega

/-- Additive closure and F₂-scalar closure are realized by the corresponding
    syntax constructors. -/
theorem span_to_generated {n d : ℕ} {u : GateVector n} :
    zeroOutputMonomialSpan d u → zeroOutputGenerated d u := by
  intro hu
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro v ⟨i, j, β, hij, hbudget, rfl⟩
    exact zeroOutputMonomial_generated ⟨i, j, β, hij, hbudget, rfl⟩
  · exact ⟨.const 0, by simp [gatePair], by simpa using (show (gatePair (.const 0)).2 = (0 : GateVector n) by funext i; simp [gatePair]), by simp [syntaxDegree]⟩
  · intro a b _ _ ha hb
    rcases ha with ⟨ga, hga0, hgau, hdeg⟩
    rcases hb with ⟨gb, hgb0, hgbv, hdegb⟩
    refine ⟨.add ga gb, ?_, ?_, ?_⟩
    · simp [gatePair, hga0, hgb0]
    · funext i
      simp [gatePair, hgau, hgbv]
    · simpa [syntaxDegree] using max_le hdeg hdegb
  · intro c a _ ha
    rcases ha with ⟨g, hg0, hgu, hdeg⟩
    refine ⟨.mul (.const c) g, ?_, ?_, ?_⟩
    · simp [gatePair, hg0]
    · rw [(zeroGate_scale g hg0 c).2, hgu]
      rfl
    · simpa [syntaxDegree] using hdeg

end FrobeniusZeroOutputExactDegreeFiltration

-- Source module: FiltrationKernel
noncomputable section
open scoped BigOperators
namespace FrobeniusZeroOutputExactDegreeFiltration

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev oneMonomial {n : ℕ} (e : Index n) : Poly n := MvPolynomial.monomial e 1
private abbrev ei {n : ℕ} (i : Fin n) (k : ℕ) : Index n := Finsupp.single i k

private theorem f2_nonzero_one {c : F2} (h : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact (h rfl).elim
  · rfl

private def monomialMass {n : ℕ} (p : Poly n) : ℕ := ∑ e ∈ p.support, (expDegree e + 1)
private def vectorMass {n : ℕ} (u : GateVector n) : ℕ := ∑ i, monomialMass (u i)

private theorem support_cancel {n : ℕ} (p : Poly n) (e : Index n) (he : e ∈ p.support) :
    (p + oneMonomial e).support = p.support.erase e := by
  classical
  have hcoeff : p.coeff e = 1 := f2_nonzero_one (MvPolynomial.mem_support_iff.mp he)
  ext x
  by_cases h : e = x
  · subst x
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      hcoeff, CharTwo.add_self_eq_zero]
  · simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, h, Ne.symm h]

private theorem erase_mass {n : ℕ} (p : Poly n) (e : Index n) (he : e ∈ p.support) :
    monomialMass (p + oneMonomial e) + (expDegree e + 1) = monomialMass p := by
  unfold monomialMass
  rw [support_cancel p e he]
  exact Finset.sum_erase_add p.support (fun z => expDegree z + 1) he

private theorem add_mass {n : ℕ} (p : Poly n) (e : Index n) :
    monomialMass (p + oneMonomial e) ≤ monomialMass p + (expDegree e + 1) := by
  classical
  have hsub : (p + oneMonomial e).support ⊆ insert e p.support := by
    intro m hm
    have h := MvPolynomial.support_add hm
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero] at h
    rcases Finset.mem_union.mp h with hm | hm
    · exact Finset.mem_insert_of_mem hm
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm))
  unfold monomialMass
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans
  by_cases h : e ∈ p.support
  · rw [Finset.insert_eq_of_mem h]
    exact Nat.le_add_right _ _
  · rw [Finset.sum_insert h]
    exact Nat.le_of_eq (Nat.add_comm _ _)

private theorem replace_mass {n : ℕ} (p : Poly n) (e f : Index n)
    (he : e ∈ p.support) (hf : expDegree f < expDegree e) :
    monomialMass (p + (oneMonomial e + oneMonomial f)) < monomialMass p := by
  rw [← add_assoc]
  have ha := erase_mass p e he
  have hb := add_mass (p + oneMonomial e) f
  omega

private theorem top_exists {n : ℕ} (u : GateVector n) (hu : u ≠ 0) :
    ∃ (i : Fin n) (e : Index n), e ∈ (u i).support ∧
      ∀ (j : Fin n) (f : Index n), f ∈ (u j).support → expDegree f ≤ expDegree e := by
  classical
  have hne : ∃ i : Fin n, ∃ e : Index n, e ∈ (u i).support := by
    by_contra! h
    apply hu
    funext i
    ext e
    have he := MvPolynomial.notMem_support_iff.mp (h i e)
    simpa using he
  let s := (Finset.univ : Finset (Fin n)).sigma (fun i => (u i).support)
  have hs : s.Nonempty := by
    obtain ⟨i,e,he⟩ := hne
    exact ⟨⟨i,e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, he⟩⟩
  obtain ⟨⟨i,e⟩, hi, he⟩ := Finset.exists_mem_eq_sup s hs (fun x => expDegree x.2)
  refine ⟨i, e, (Finset.mem_sigma.mp hi).2, ?_⟩
  intro j f hf
  rw [← he]
  exact Finset.le_sup (s := s) (f := fun x => expDegree x.2)
    (b := ⟨j,f⟩) (Finset.mem_sigma.mpr ⟨Finset.mem_univ j, hf⟩)

private theorem lower_part_zero {n : ℕ} (u : GateVector n) (M : ℕ) (s : Index n)
    (hs : expDegree s = M + 2)
    (hTop : ∀ j e, e ∈ (u j).support → expDegree e ≤ M) (j : Fin n) :
    MvPolynomial.coeff s (MvPolynomial.X j * u j) = 0 := by
  change MvPolynomial.coeff s (oneMonomial (ei j 1) * u j) = 0
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs with h
  · rw [one_mul]
    apply MvPolynomial.notMem_support_iff.mp
    intro hm
    have he : s - ei j 1 + ei j 1 = s := tsub_add_cancel_of_le h
    have hd := congrArg expDegree he
    simp only [expDegree_add, expDegree_single, hs] at hd
    have ht := hTop j (s - ei j 1) hm
    omega
  · rfl

private theorem matching_term {n : ℕ} (u : GateVector n)
    (hZero : ∑ j : Fin n, booleanGenerator j * u j = 0)
    {i : Fin n} {e : Index n} (he : e ∈ (u i).support)
    (hTop : ∀ j f, f ∈ (u j).support → expDegree f ≤ expDegree e) :
    ∃ (j : Fin n) (b : Index n), j ≠ i ∧
      e = b + ei j 2 ∧ b + ei i 2 ∈ (u j).support := by
  classical
  let s := e + ei i 2
  have hs : expDegree s = expDegree e + 2 := by simp [s]
  let L (j : Fin n) := MvPolynomial.coeff s ((MvPolynomial.X j : Poly n)^2 * u j)
  have hL : ∑ j : Fin n, L j = 0 := by
    have h := congrArg (MvPolynomial.coeff s) hZero
    simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, booleanGenerator, add_mul,
      MvPolynomial.coeff_add, lower_part_zero u (expDegree e) s hs hTop, add_zero] at h
    exact h
  have hi : L i = 1 := by
    dsimp [L, s]
    rw [MvPolynomial.X_pow_eq_monomial, add_comm e, MvPolynomial.coeff_monomial_mul, one_mul]
    exact f2_nonzero_one (MvPolynomial.mem_support_iff.mp he)
  have hOther : ∃ j, j ≠ i ∧ L j ≠ 0 := by
    by_contra! hn
    rw [Finset.sum_eq_single i (fun j _ hj => hn j hj) (by simp), hi] at hL
    exact one_ne_zero hL
  obtain ⟨j, hji, hjL⟩ := hOther
  have hFormula : L j = if ei j 2 ≤ s then MvPolynomial.coeff (s - ei j 2) (u j) else 0 := by
    dsimp [L]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    simp only [one_mul]
  have hOK : ei j 2 ≤ s := by
    by_contra hn
    exact hjL (by rw [hFormula, if_neg hn])
  have hj : s - ei j 2 ∈ (u j).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [hFormula, if_pos hOK] at hjL
    exact hjL
  have hE : ei j 2 ≤ e := by
    rw [Finsupp.single_le_iff] at hOK ⊢
    simpa [s, Finsupp.add_apply, Finsupp.single_apply, hji, Ne.symm hji] using hOK
  let b := e - ei j 2
  have hb : b + ei j 2 = e := tsub_add_cancel_of_le hE
  have hb' : b + ei i 2 = s - ei j 2 := by
    apply (eq_tsub_iff_add_eq_of_le hOK).mpr
    calc
      b + ei i 2 + ei j 2 = (b + ei j 2) + ei i 2 := by ac_rfl
      _ = s := by rw [hb]
  exact ⟨j, b, hji, hb.symm, by rw [hb']; exact hj⟩

private def paired {n : ℕ} (i j : Fin n) (b : Index n) : GateVector n :=
  fun k => oneMonomial b * commutatorVector i j k

private theorem paired_polynomial {n : ℕ} (b : Index n) (i : Fin n) :
    oneMonomial b * booleanGenerator i = oneMonomial (b + ei i 2) + oneMonomial (b + ei i 1) := by
  rw [booleanGenerator, mul_add, MvPolynomial.X_pow_eq_monomial]
  change oneMonomial b * oneMonomial (ei i 2) + oneMonomial b * oneMonomial (ei i 1) = _
  simp [MvPolynomial.monomial_mul]

private theorem paired_left {n : ℕ} (i j : Fin n) (b : Index n) (h : i ≠ j) :
    paired i j b i = oneMonomial (b + ei j 2) + oneMonomial (b + ei j 1) := by
  simpa [paired, commutatorVector, unitVector, h] using paired_polynomial b j

private theorem paired_right {n : ℕ} (i j : Fin n) (b : Index n) (h : i ≠ j) :
    paired i j b j = oneMonomial (b + ei i 2) + oneMonomial (b + ei i 1) := by
  simpa [paired, commutatorVector, unitVector, Ne.symm h] using paired_polynomial b i

private theorem paired_other {n : ℕ} (i j : Fin n) (b : Index n) (k : Fin n)
    (hi : k ≠ i) (hj : k ≠ j) : paired i j b k = 0 := by
  simp [paired, commutatorVector, unitVector, hi, hj]

private theorem paired_bound {n d : ℕ} (i j : Fin n) (b : Index n) (hne : i ≠ j)
    (hm : indexMu b + 2 ≤ d) (k : Fin n) : SupportBound d (paired i j b k) := by
  have h (l : Fin n) : SupportBound d (oneMonomial (b + ei l 2) + oneMonomial (b + ei l 1)) := by
    apply bounded_add (bounded_monomial (by rw [muIndex_add_single_two]; omega))
    apply bounded_monomial
    have hb := muIndex_add_single_one_le b l
    change indexMu (b + Finsupp.single l 1) + 1 ≤ d
    omega
  by_cases hi : k = i
  · subst k; rw [paired_left _ _ _ hne]; exact h j
  by_cases hj : k = j
  · subst k; rw [paired_right _ _ _ hne]; exact h i
  · rw [paired_other _ _ _ _ hi hj]
    simp [SupportBound]

private theorem paired_sum {n : ℕ} (i j : Fin n) (b : Index n) :
    ∑ k : Fin n, booleanGenerator k * paired i j b k = 0 := by
  classical
  simp only [paired, commutatorVector, unitVector, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show booleanGenerator j * (oneMonomial b * booleanGenerator i) =
      booleanGenerator i * (oneMonomial b * booleanGenerator j) by ring,
    CharTwo.add_self_eq_zero]

private theorem paired_span {n d : ℕ} (i j : Fin n) (b : Index n) (hn : i ≠ j)
    (hdeg : indexMu b + 2 ≤ d) : zeroOutputMonomialSpan d (paired i j b) := by
  classical
  have hb : exponentMonomial (fun k => b k) = oneMonomial b := by
    change exponentMonomial (fun k => b k) = MvPolynomial.monomial b (1 : F2)
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    unfold exponentMonomial
    rw [Finsupp.prod_fintype _ _ (by simp)]
  apply Submodule.subset_span
  have hv : i.val ≠ j.val := fun e => hn (Fin.ext e)
  rcases lt_or_gt_of_ne hv with h | h
  · refine ⟨i, j, (fun k => b k), h, hdeg, ?_⟩
    rw [hb]
    rfl
  · refine ⟨j,i,(fun k => b k),h,hdeg,?_⟩
    funext k
    simp [paired, hb, commutatorVector, add_comm (booleanGenerator j * unitVector i k)]

private theorem paired_decreases {n : ℕ} (u : GateVector n) (i j : Fin n) (b : Index n)
    (hij : i ≠ j) (hi : b + ei j 2 ∈ (u i).support) (hj : b + ei i 2 ∈ (u j).support) :
    vectorMass (u + paired i j b) < vectorMass u := by
  unfold vectorMass
  apply Finset.sum_lt_sum
  · intro k _
    change monomialMass (u k + paired i j b k) ≤ monomialMass (u k)
    by_cases hki : k = i
    · subst k
      rw [paired_left _ _ _ hij]
      exact (replace_mass (u i) _ _ hi (by simp)).le
    by_cases hkj : k = j
    · subst k
      rw [paired_right _ _ _ hij]
      exact (replace_mass (u j) _ _ hj (by simp)).le
    · simp [paired_other i j b k hki hkj]
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    change monomialMass (u i + paired i j b i) < monomialMass (u i)
    rw [paired_left _ _ _ hij]
    exact replace_mass (u i) _ _ hi (by simp)

/-- Cancel a leading term pair. Each of its two coordinates replaces one
highest-degree monomial by a monomial of strictly smaller degree. -/
theorem filtered_kernel_span {n d : ℕ} (u : GateVector n)
    (hu : ∀ i, SupportBound d (u i))
    (hZero : ∑ j : Fin n, booleanGenerator j * u j = 0) : zeroOutputMonomialSpan d u := by
  classical
  induction u using (measure (@vectorMass n)).wf.induction with
  | h u ih =>
    by_cases hz : u = 0
    · subst u; exact Submodule.zero_mem _
    obtain ⟨i, e, he, hTop⟩ := top_exists u hz
    obtain ⟨j, b, hji, hE, hB⟩ := matching_term u hZero he hTop
    rw [hE] at he
    have hdeg := hu i _ he
    rw [muIndex_add_single_two] at hdeg
    have hdeg' : indexMu b + 2 ≤ d := by omega
    let w := paired i j b
    have hwn : zeroOutputMonomialSpan d w := paired_span i j b (Ne.symm hji) hdeg'
    have hbound (k : Fin n) : SupportBound d ((u + w) k) :=
      bounded_add (hu k) (paired_bound i j b (Ne.symm hji) hdeg' k)
    have hsum : ∑ k : Fin n, booleanGenerator k * (u + w) k = 0 := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hZero, w, paired_sum, add_zero]
    have hstep : vectorMass (u + w) < vectorMass u := paired_decreases u i j b (Ne.symm hji) he hB
    have hnew : zeroOutputMonomialSpan d (u + w) := ih (u + w) hstep hbound hsum
    have htotal := Submodule.add_mem _ hnew hwn
    have heq : u + w + w = u := by
      funext k
      change u k + w k + w k = u k
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [heq] at htotal
    exact htotal

end FrobeniusZeroOutputExactDegreeFiltration

-- Source module: FiltrationFinish
noncomputable section
open scoped BigOperators
namespace FrobeniusZeroOutputExactDegreeFiltration

private def powerGate {n : ℕ} (i : Fin n) : ℕ → Gate n
  | 0 => .const 1
  | e + 1 => .mul (powerGate i e) (.variable i)

private theorem powerGate_spec {n : ℕ} (i : Fin n) (e : ℕ) :
    (gatePair (powerGate i e)).1 = (MvPolynomial.X i : Poly n) ^ e ∧
    syntaxDegree (powerGate i e) = e := by
  induction e with
  | zero => simp [powerGate, gatePair, syntaxDegree]
  | succ e ih => simp [powerGate, gatePair, syntaxDegree, ih.1, ih.2, pow_succ]

private theorem productGate_exists {n : ℕ} (m : Index n) (s : Finset (Fin n)) :
    ∃ g : Gate n, (gatePair g).1 = (∏ i ∈ s, (MvPolynomial.X i : Poly n) ^ m i) ∧
      syntaxDegree g = ∑ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 1, by simp [gatePair], by simp [syntaxDegree]⟩
  | @insert i s hi ih =>
    obtain ⟨g, hVal, hDeg⟩ := ih
    have hiP := powerGate_spec i (m i)
    refine ⟨.mul (powerGate i (m i)) g, ?_, ?_⟩
    · simp only [gatePair, hiP.1, hVal, Finset.prod_insert hi]
    · simp only [syntaxDegree, hiP.2, hDeg, Finset.sum_insert hi]

private theorem monomialGate_exists {n : ℕ} (m : Index n) (c : F2) :
    ∃ g : Gate n, (gatePair g).1 = MvPolynomial.monomial m c ∧ syntaxDegree g = expDegree m := by
  obtain ⟨g, h, hd⟩ := productGate_exists m Finset.univ
  refine ⟨.mul (.const c) g, ?_, by simp [syntaxDegree, hd, expDegree]⟩
  simp only [gatePair, h, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (by simp)]

private theorem sumGate_exists {n d : ℕ} {α : Type*} (s : Finset α) (p : α → Poly n)
    (hp : ∀ i ∈ s, ∃ g : Gate n, (gatePair g).1 = p i ∧ syntaxDegree g ≤ d) :
    ∃ g : Gate n, (gatePair g).1 = ∑ i ∈ s, p i ∧ syntaxDegree g ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 0, by simp [gatePair], by simp [syntaxDegree]⟩
  | @insert i s hi ih =>
    obtain ⟨a, hA, hAD⟩ := hp i (Finset.mem_insert_self i s)
    obtain ⟨b, hB, hBD⟩ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    refine ⟨.add a b, ?_, ?_⟩
    · simp [gatePair, hA, hB, Finset.sum_insert hi]
    · simpa [syntaxDegree] using max_le hAD hBD

private theorem polynomialGate_exists {n d : ℕ} (f : Poly n) (hf : f.totalDegree ≤ d) :
    ∃ g : Gate n, (gatePair g).1 = f ∧ syntaxDegree g ≤ d := by
  obtain ⟨g, hg, hd⟩ := sumGate_exists f.support (fun e => MvPolynomial.monomial e (f.coeff e)) (d := d)
    (fun e he => by
      obtain ⟨g, hg, hd⟩ := monomialGate_exists e (f.coeff e)
      exact ⟨g, hg, hd.trans_le ((expDegree_le_totalDegree he).trans hf)⟩)
  exact ⟨g, hg.trans f.as_sum.symm, hd⟩

private theorem generated_implies_filtration {n d : ℕ} {u : GateVector n}
    (h : zeroOutputGenerated d u) : zeroOutputFiltration d u := by
  rcases h with ⟨g, hzero, hu, hd⟩
  subst u
  constructor
  · intro i
    exact supportBound_filtration.mp (bounded_mono hd (gatePair_support g i))
  · have h := gatePair_boolean_sum g
    simpa [hzero] using h

private theorem filtration_implies_span {n d : ℕ} {u : GateVector n}
    (h : zeroOutputFiltration d u) : zeroOutputMonomialSpan d u :=
  filtered_kernel_span u (fun i => supportBound_filtration.mpr (h.1 i)) h.2

private theorem exact_zero_space : ExactZeroOutputSpace := by
  intro n d u
  exact ⟨⟨fun h => filtration_implies_span (generated_implies_filtration h), span_to_generated⟩,
    ⟨fun h => generated_implies_filtration (span_to_generated h), filtration_implies_span⟩⟩

private theorem exact_pair_criterion : ExactPairCriterion := by
  intro n d f u
  constructor
  · rintro ⟨g, rfl, rfl, hg⟩
    exact ⟨(gatePair_output_degree_le g).trans hg,
      fun i => supportBound_filtration.mp (bounded_mono hg (gatePair_support g i)), gatePair_boolean_sum g⟩
  · intro h
    obtain ⟨g, hg, hd⟩ := polynomialGate_exists f h.1
    let v := (gatePair g).2
    have hv : ∑ i : Fin n, booleanGenerator i * v i = f ^ 2 + f := by
      simpa [v, hg] using gatePair_boolean_sum g
    have hh : zeroOutputFiltration d (u + v) := by
      constructor
      · intro i
        exact supportBound_filtration.mp (bounded_add (supportBound_filtration.mpr (h.2.1 i))
          (bounded_mono hd (gatePair_support g i)))
      · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h.2.2, hv, CharTwo.add_self_eq_zero]
    obtain ⟨q, hq, hvQ, hdQ⟩ := span_to_generated (filtration_implies_span hh)
    refine ⟨.add g q, by simp [gatePair, hg, hq], ?_, ?_⟩
    · funext i
      simp only [gatePair, hvQ, Pi.add_apply]
      change v i + (u i + v i) = u i
      rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · exact max_le hd hdQ

theorem complete_filtration : FullStatement := ⟨exact_zero_space, exact_pair_criterion⟩

end FrobeniusZeroOutputExactDegreeFiltration

-- FavorableCube
noncomputable section
open scoped BigOperators

namespace FavorableFrobenius

abbrev Exp (n : ℕ) := Fin n →₀ ℕ
abbrev weight {n : ℕ} (e : Exp n) := FrobeniusZeroOutputExactDegreeFiltration.indexMu e
abbrev ordinary {n : ℕ} (e : Exp n) := FrobeniusZeroOutputExactDegreeFiltration.expDegree e

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def cubePoint {n : ℕ} (s : Finset (Fin n)) (q : ↥s → F2) (i : Fin n) : F2 :=
  if hi : i ∈ s then q ⟨i, hi⟩ else 0

theorem cubePoint_at {n : ℕ} (s : Finset (Fin n)) (q : ↥s → F2) {i : Fin n} (hi : i ∈ s) :
    cubePoint s q i = q ⟨i, hi⟩ := by simp [cubePoint, hi]

private theorem f2_zero_or_one (c : F2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem monomial_cube_moment {n : ℕ} (s : Finset (Fin n)) (e : Exp n) (c : F2) :
    (∑ q : ↥s → F2, MvPolynomial.eval (cubePoint s q) (MvPolynomial.monomial e c)) =
      if e.support = s then c else 0 := by
  classical
  by_cases hsub : e.support ⊆ s
  · by_cases he : e.support = s
    · have hterm (q : ↥s → F2) :
          MvPolynomial.eval (cubePoint s q) (MvPolynomial.monomial e c) =
            if q = 1 then c else 0 := by
        by_cases hq : q = 1
        · subst q
          rw [if_pos rfl, MvPolynomial.eval_monomial]
          have hp : (e.prod fun i a => cubePoint s (1 : ↥s → F2) i ^ a) = 1 := by
            unfold Finsupp.prod
            apply Finset.prod_eq_one
            intro i hi
            change cubePoint s (1 : ↥s → F2) i ^ e i = 1
            rw [cubePoint_at s 1 (hsub hi)]
            simp
          rw [hp, mul_one]
        · rw [if_neg hq, MvPolynomial.eval_monomial]
          have hmiss : ∃ i, q i = 0 := by
            by_contra! hn
            apply hq
            funext i
            exact (f2_zero_or_one (q i)).resolve_left (hn i)
          obtain ⟨i, hi⟩ := hmiss
          have his : i.val ∈ e.support := he ▸ i.property
          have hpos : e i.val ≠ 0 := Finsupp.mem_support_iff.mp his
          have hp : (e.prod fun j a => cubePoint s q j ^ a) = 0 := by
            unfold Finsupp.prod
            apply Finset.prod_eq_zero his
            change cubePoint s q i.val ^ e i.val = 0
            rw [cubePoint_at s q i.property, hi, zero_pow hpos]
          rw [hp, mul_zero]
      simp only [hterm, if_pos he]
      simp
    · rw [if_neg he]
      have hmiss : ∃ i ∈ s, e i = 0 := by
        by_contra! hn
        apply he
        exact Finset.Subset.antisymm hsub (fun i hi => Finsupp.mem_support_iff.mpr (hn i hi))
      obtain ⟨i, his, hie⟩ := hmiss
      let j : ↥s := ⟨i, his⟩
      let flip (q : ↥s → F2) := Function.update q j (q j + 1)
      have hinv (q : ↥s → F2) : flip (flip q) = q := by
        funext v
        by_cases hv : v = j
        · subst v
          simp [flip, add_assoc, CharTwo.add_self_eq_zero]
        · simp [flip, hv]
      have hne (q : ↥s → F2) : flip q ≠ q := by
        intro h
        have hh := congrArg (fun f : ↥s → F2 => f j) h
        simp only [flip, Function.update_self] at hh
        have hzero := add_left_cancel (show q j + 1 = q j + 0 by rw [add_zero]; exact hh)
        exact one_ne_zero hzero
      have hsame (q : ↥s → F2) :
          MvPolynomial.eval (cubePoint s (flip q)) (MvPolynomial.monomial e c) =
          MvPolynomial.eval (cubePoint s q) (MvPolynomial.monomial e c) := by
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
        congr 1
        apply Finsupp.prod_congr
        intro v hv
        have hnevi : v ≠ i := by
          intro h
          subst v
          exact (Finsupp.mem_support_iff.mp hv) hie
        have hne' : (⟨v, hsub hv⟩ : ↥s) ≠ j := fun h => hnevi (congrArg Subtype.val h)
        simp [cubePoint, hsub hv, flip, hne']
      apply Finset.sum_ninvolution (g := flip)
      · intro q
        rw [hsame, CharTwo.add_self_eq_zero]
      · intro q _ hq
        exact hne q hq
      · intro q
        exact Finset.mem_univ _
      · exact hinv
  · have he : e.support ≠ s := fun h => hsub (h ▸ Finset.Subset.refl s)
    rw [if_neg he]
    obtain ⟨i, hie, his⟩ : ∃ i ∈ e.support, i ∉ s := by
      by_contra! h
      exact hsub h
    apply Finset.sum_eq_zero
    intro q _
    rw [MvPolynomial.eval_monomial]
    have hp : (e.prod fun j a => cubePoint s q j ^ a) = 0 := by
      unfold Finsupp.prod
      apply Finset.prod_eq_zero hie
      simp [cubePoint, his, zero_pow (Finsupp.mem_support_iff.mp hie)]
    rw [hp, mul_zero]

theorem cube_moment {n : ℕ} (s : Finset (Fin n)) (p : Poly n) :
    (∑ q : ↥s → F2, MvPolynomial.eval (cubePoint s q) p) =
      ∑ e ∈ p.support, if e.support = s then p.coeff e else 0 := by
  classical
  calc
    _ = ∑ q : ↥s → F2, ∑ e ∈ p.support,
        MvPolynomial.eval (cubePoint s q) (MvPolynomial.monomial e (p.coeff e)) := by
          apply Finset.sum_congr rfl
          intro q _
          conv_lhs => rw [MvPolynomial.as_sum p]
          rw [map_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e _ => monomial_cube_moment s e (p.coeff e))

theorem clauseGenerator_eval_zero {n : ℕ} (q : Fin n → F2) (i : Fin n) :
    MvPolynomial.eval q (booleanGenerator i) = 0 := by
  simp [booleanGenerator, FrobeniusZeroOutputExactDegreeFiltration.f2_sq, CharTwo.add_self_eq_zero]

theorem ordinary_support_card_le {n : ℕ} (e : Exp n) : e.support.card ≤ ordinary e := by
  change e.support.card ≤ FrobeniusZeroOutputExactDegreeFiltration.expDegree e
  rw [FrobeniusZeroOutputExactDegreeFiltration.expDegree_apply]
  unfold Finsupp.sum
  simpa using (Finset.sum_le_sum (s := e.support) (f := fun _ => (1 : ℕ))
    (g := fun i => e i) (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))

private theorem ordinary_support_strict {n : ℕ} (e : Exp n) (i : Fin n) (hi : 2 ≤ e i) :
    e.support.card < ordinary e := by
  change e.support.card < FrobeniusZeroOutputExactDegreeFiltration.expDegree e
  rw [FrobeniusZeroOutputExactDegreeFiltration.expDegree_apply]
  unfold Finsupp.sum
  exact (by
    simpa using (Finset.sum_lt_sum (f := fun _ => (1 : ℕ)) (g := fun j => e j)
      (fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
      ⟨i, Finsupp.mem_support_iff.mpr (by omega), by omega⟩))

theorem top_squarefree_impossible {n d : ℕ} {p : Poly n} (hp : booleanZero p)
    (hd : p.totalDegree ≤ d) {e : Exp n} (he : e ∈ p.support)
    (het : ordinary e = d) : ∃ i, 2 ≤ e i := by
  classical
  by_contra! hsmall
  have hs : e.support.card = d := by
    rw [← het]
    change e.support.card = FrobeniusZeroOutputExactDegreeFiltration.expDegree e
    rw [FrobeniusZeroOutputExactDegreeFiltration.expDegree_apply]
    unfold Finsupp.sum
    calc
      _ = ∑ _ ∈ e.support, (1 : ℕ) := by simp
      _ = ∑ i ∈ e.support, e i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne := Finsupp.mem_support_iff.mp hi
        have hh := hsmall i
        omega
  have hunique (b : Exp n) (hb : b ∈ p.support) (hbs : b.support = e.support) : b = e := by
    have hbdeg : ordinary b ≤ d :=
      (FrobeniusZeroOutputExactDegreeFiltration.expDegree_le_totalDegree hb).trans hd
    have hbsmall (j : Fin n) : b j < 2 := by
      by_contra! hj
      have hstrict := ordinary_support_strict b j hj
      rw [hbs, hs] at hstrict
      omega
    ext j
    by_cases hj : j ∈ e.support
    · have hbe : b j ≠ 0 := Finsupp.mem_support_iff.mp (hbs ▸ hj)
      have hee := Finsupp.mem_support_iff.mp hj
      have hbl := hbsmall j
      have hel := hsmall j
      omega
    · have hbz : b j = 0 := Finsupp.notMem_support_iff.mp (hbs ▸ hj)
      rw [hbz, Finsupp.notMem_support_iff.mp hj]
  have hm := cube_moment e.support p
  have hz : (∑ q : ↥e.support → F2, MvPolynomial.eval (cubePoint e.support q) p) = 0 :=
    Finset.sum_eq_zero (fun q _ => hp (cubePoint e.support q))
  rw [hz] at hm
  have hsum : (∑ b ∈ p.support, if b.support = e.support then p.coeff b else 0) = p.coeff e := by
    calc
      _ = ∑ b ∈ p.support, if b = e then p.coeff b else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hbe : b.support = e.support
        · simp [hbe, hunique b hb hbe]
        · simp [hbe, show b ≠ e from fun h => hbe (h ▸ rfl)]
      _ = _ := by simp [he]
  rw [hsum] at hm
  exact (MvPolynomial.mem_support_iff.mp he) hm.symm

end FavorableFrobenius

-- FavorableReduction
noncomputable section
open scoped BigOperators

namespace FavorableFrobenius

open FrobeniusZeroOutputExactDegreeFiltration (expDegree_apply expDegree_add
  expDegree_single expDegree_le_totalDegree muIndex_le_degree)
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev E {n : ℕ} (j : Fin n) (k : ℕ) : Exp n := Finsupp.single j k
private abbrev M {n : ℕ} (e : Exp n) : Poly n := MvPolynomial.monomial e 1
private def mass {n : ℕ} (p : Poly n) : ℕ := ∑ e ∈ p.support, (ordinary e + 1)

private theorem degree_mono {n : ℕ} (p : Poly n) {d : ℕ}
    (h : ∀ e ∈ p.support, ordinary e ≤ d) : p.totalDegree ≤ d := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_le fun e he => by rw [← expDegree_apply]; exact h e he

private theorem c_one_of_nonzero (c : F2) (h : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact (h rfl).elim
  · rfl

private theorem support_cancelled {n : ℕ} (p : Poly n) (e : Exp n) (he : e ∈ p.support) :
    (p + M e).support = p.support.erase e := by
  classical
  have hcoeff : p.coeff e = 1 := c_one_of_nonzero _ (MvPolynomial.mem_support_iff.mp he)
  ext b
  by_cases hb : e = b
  · subst b
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      hcoeff, CharTwo.add_self_eq_zero]
  · simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      hb, Ne.symm hb]

private theorem mass_add_monomial_le {n : ℕ} (p : Poly n) (e : Exp n) :
    mass (p + M e) ≤ mass p + (ordinary e + 1) := by
  classical
  have hsub : (p + M e).support ⊆ insert e p.support := by
    intro m hm
    have hm := MvPolynomial.support_add hm
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero] at hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.mem_insert_of_mem hm
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm))
  unfold mass
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans
  by_cases h : e ∈ p.support
  · rw [Finset.insert_eq_of_mem h]
    exact Nat.le_add_right _ _
  · rw [Finset.sum_insert h]
    exact Nat.le_of_eq (Nat.add_comm _ _)

private theorem mass_reduce {n : ℕ} (p : Poly n) (e b : Exp n) (he : e ∈ p.support)
    (hb : ordinary b < ordinary e) : mass ((p + M e) + M b) < mass p := by
  have h := mass_add_monomial_le (p + M e) b
  have ha : mass (p + M e) + (ordinary e + 1) = mass p := by
    unfold mass
    rw [support_cancelled p e he]
    exact Finset.sum_erase_add p.support (fun x => ordinary x + 1) he
  omega

private theorem select_top {n : ℕ} (p : Poly n) (hp : p ≠ 0) :
    ∃ e ∈ p.support, ordinary e = p.totalDegree := by
  classical
  have hne : p.support.Nonempty := by simpa using hp
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup p.support hne ordinary
  refine ⟨e, he, hsup.symm.trans ?_⟩
  unfold MvPolynomial.totalDegree
  exact Finset.sup_congr rfl (fun b _ => expDegree_apply b)

private theorem booleanGenerator_times_monomial {n : ℕ} (i : Fin n) (b : Exp n) :
    booleanGenerator i * M b = M (b + E i 2) + M (b + E i 1) := by
  classical
  rw [booleanGenerator, add_mul, MvPolynomial.X_pow_eq_monomial]
  change (MvPolynomial.monomial (E i 2) (1 : F2)) * M b +
    (MvPolynomial.monomial (E i 1) (1 : F2)) * M b = _
  simp only [MvPolynomial.monomial_mul, one_mul, add_comm (E i 2), add_comm (E i 1)]

theorem degree_controlled_decomposition {n D : ℕ} (p : Poly n)
    (hzero : booleanZero p) (hd : p.totalDegree ≤ D) :
    ∃ v : GateVector n, p = ∑ i, booleanGenerator i * v i ∧
      ∀ i, (v i).totalDegree ≤ D - 2 := by
  classical
  have aux (m : ℕ) : ∀ p : Poly n, mass p = m → booleanZero p → p.totalDegree ≤ D →
      ∃ v : GateVector n, p = ∑ i, booleanGenerator i * v i ∧
        ∀ i, (v i).totalDegree ≤ D - 2 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p hm hp hd
      by_cases h0 : p = 0
      · subst p
        exact ⟨fun _ => 0, by simp, fun _ => by simp⟩
      obtain ⟨e, he, htop⟩ := select_top p h0
      obtain ⟨i, hi⟩ := top_squarefree_impossible hp (le_refl _) he htop
      have hsingle : E i 2 ≤ e := Finsupp.single_le_iff.mpr hi
      let b := e - E i 2
      let l := b + E i 1
      have hb : b + E i 2 = e := tsub_add_cancel_of_le hsingle
      have hbd : ordinary b + 2 = ordinary e := by
        rw [← expDegree_single i 2, ← expDegree_add, hb]
      have hld : ordinary l = ordinary b + 1 := by simp [l]
      have hlt : ordinary l < ordinary e := by omega
      have hUpper : ordinary e ≤ D := htop.trans_le hd
      have hprod : booleanGenerator i * M b = M e + M l := by
        rw [booleanGenerator_times_monomial, hb]
      let p' := (p + M e) + M l
      have hm' : mass p' < m := (mass_reduce p e l he hlt).trans_eq hm
      have hform : p' = p + booleanGenerator i * M b := by
        rw [hprod]; exact add_assoc _ _ _
      have hz' : booleanZero p' := by
        intro x
        simp [hform, map_add, map_mul, clauseGenerator_eval_zero, hp x]
      have hd' : p'.totalDegree ≤ D := by
        apply degree_mono
        intro z hz
        rcases Finset.mem_union.mp (MvPolynomial.support_add hz) with hz | hz
        · rw [support_cancelled p e he] at hz
          exact (expDegree_le_totalDegree (Finset.mem_of_mem_erase hz)).trans hd
        · rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hz
          exact hz.symm ▸ hlt.le.trans hUpper
      obtain ⟨v, hv, hvd⟩ := ih (mass p') hm' p' rfl hz' hd'
      refine ⟨fun j => v j + if j = i then M b else 0, ?_, ?_⟩
      · have hsum : (∑ j : Fin n, booleanGenerator j * (if j = i then M b else 0)) =
            booleanGenerator i * M b := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [hj]
          · simp
        simp only [mul_add, Finset.sum_add_distrib, hsum, ← hv, hform]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · intro j
        by_cases hj : j = i
        · have hMb : (M b).totalDegree ≤ D - 2 := by
            rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, ← expDegree_apply]
            change ordinary b ≤ D - 2
            omega
          simpa [hj] using (MvPolynomial.totalDegree_add (v j) (M b)).trans (max_le (hvd j) hMb)
        · simpa [hj] using hvd j
  exact aux (mass p) p rfl hzero hd

theorem boolean_weight_drop {n D : ℕ} (p : Poly n) (hp : booleanZero p)
    (hd : p.totalDegree ≤ D) {e : Exp n} (he : e ∈ p.support) : weight e ≤ D - 1 := by
  classical
  have ho : ordinary e ≤ D := (expDegree_le_totalDegree he).trans hd
  by_cases hlt : ordinary e < D
  · have h : weight e ≤ ordinary e := muIndex_le_degree e
    omega
  · have heD : ordinary e = D := by omega
    obtain ⟨i, hi⟩ := top_squarefree_impossible hp hd he heD
    have hstrict : weight e < ordinary e := by
      unfold weight FrobeniusZeroOutputExactDegreeFiltration.indexMu
        FrobeniusZeroOutputExactDegreeFiltration.mu ordinary
        FrobeniusZeroOutputExactDegreeFiltration.expDegree
      exact Finset.sum_lt_sum (fun j _ => by omega)
        ⟨i, Finset.mem_univ _, by omega⟩
    omega

end FavorableFrobenius

-- FavorableUpper
noncomputable section
open scoped BigOperators

namespace FavorableFrobenius

open FrobeniusZeroOutputExactDegreeFiltration (SupportBound supportBound_filtration
  muIndex_add_le muIndex_le_degree expDegree_le_totalDegree complete_filtration gatePair_support)

private def fromFiltered {n : ℕ} : FrobeniusZeroOutputExactDegreeFiltration.Gate n → Gate n
  | .const c => .const c
  | .variable i => .variable i
  | .add a b => .add (fromFiltered a) (fromFiltered b)
  | .mul a b => .mul (fromFiltered a) (fromFiltered b)

private theorem fromFiltered_pair {n : ℕ} (g : FrobeniusZeroOutputExactDegreeFiltration.Gate n) :
    gatePair (fromFiltered g) = FrobeniusZeroOutputExactDegreeFiltration.gatePair g := by
  induction g with
  | const c => rfl
  | «variable» j => rfl
  | add a b ha hb => simp only [fromFiltered, gatePair, ha, hb, FrobeniusZeroOutputExactDegreeFiltration.gatePair]
  | mul a b ha hb => simp only [fromFiltered, gatePair, ha, hb, FrobeniusZeroOutputExactDegreeFiltration.gatePair]

private theorem fromFiltered_degree {n : ℕ} (g : FrobeniusZeroOutputExactDegreeFiltration.Gate n) :
    syntaxDegree (fromFiltered g) = FrobeniusZeroOutputExactDegreeFiltration.syntaxDegree g := by
  induction g with
  | const c => rfl
  | «variable» j => rfl
  | add a b ha hb => simp only [fromFiltered, syntaxDegree, ha, hb, FrobeniusZeroOutputExactDegreeFiltration.syntaxDegree]
  | mul a b ha hb => simp only [fromFiltered, syntaxDegree, ha, hb, FrobeniusZeroOutputExactDegreeFiltration.syntaxDegree]

private theorem fromFiltered_surjective {n : ℕ} : Function.Surjective (fromFiltered (n := n)) := by
  intro g
  induction g with
  | const c => exact ⟨.const c, rfl⟩
  | «variable» i => exact ⟨.variable i, rfl⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨.add a' b', rfl⟩
  | mul a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨.mul a' b', rfl⟩

theorem exact_gate_support {n : ℕ} (g : Gate n) (i : Fin n) :
    SupportBound (syntaxDegree g) ((gatePair g).2 i) := by
  obtain ⟨a, rfl⟩ := fromFiltered_surjective g
  rw [fromFiltered_pair, fromFiltered_degree]
  exact gatePair_support a i

private theorem weighted_one_add {n D : ℕ} (f : Poly n) (hp : booleanZero f)
    (hd : f.totalDegree ≤ D) {e : Exp n} (he : e ∈ (1 + f).support) : weight e ≤ D - 1 := by
  classical
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with he | he
  · rw [MvPolynomial.support_one, Finset.mem_singleton] at he
    subst e
    simp [weight, FrobeniusZeroOutputExactDegreeFiltration.mu]
  · exact boolean_weight_drop f hp hd he

theorem favorable_bounded {n D : ℕ} (hD : 2 ≤ D) (f : Poly n)
    (hp : booleanZero f) (hdeg : f.totalDegree ≤ D) :
    ∃ g : Gate n, (gatePair g).1 = f ∧ favorable f (gatePair g).2 ∧ syntaxDegree g ≤ 2 * D - 2 := by
  classical
  obtain ⟨v, hv, hvd⟩ := degree_controlled_decomposition f hp hdeg
  let u : GateVector n := fun i => (1 + f) * v i
  have hweight (i : Fin n) : SupportBound (2 * D - 2) (u i) := by
    intro e he
    change e ∈ ((1 + f) * v i).support at he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (1 + f) (v i) he)
    have hA := weighted_one_add f hp hdeg ha
    have hB : weight b ≤ D - 2 := (muIndex_le_degree b).trans ((expDegree_le_totalDegree hb).trans (hvd i))
    have hsum : weight (a + b) ≤ weight a + weight b := muIndex_add_le a b
    change weight (a + b) + 1 ≤ 2 * D - 2
    omega
  have hid : (∑ i : Fin n, booleanGenerator i * u i) = f ^ 2 + f := by
    calc
      _ = ∑ i : Fin n, (1 + f) * (booleanGenerator i * v i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [u]
        ring
      _ = _ := by rw [← Finset.mul_sum, ← hv]; ring
  obtain ⟨g, hg, hu, hG⟩ := (complete_filtration.2 n (2 * D - 2) f u).mpr
    ⟨hdeg.trans (by omega), fun i => supportBound_filtration.mp (hweight i), hid⟩
  refine ⟨fromFiltered g, ?_, ?_, ?_⟩
  · rw [fromFiltered_pair, hg]
  · intro i
    rw [fromFiltered_pair, hu]
    exact ⟨v i, rfl⟩
  · rwa [fromFiltered_degree]

end FavorableFrobenius

-- FavorableWitness
noncomputable section
open scoped BigOperators

namespace FavorableFrobenius

open MvPolynomial (C X monomial)
open FrobeniusZeroOutputExactDegreeFiltration (f2_sq)
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev digit {n : ℕ} (i : Fin n) (k : ℕ) : Exp n := Finsupp.single i k

def tailExp {n : ℕ} (s : Finset (Fin n)) : Exp n := ∑ i ∈ s, digit i 1

theorem tailExp_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    tailExp s i = if i ∈ s then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tailExp]
  | @insert j s hj ih =>
    have hh : tailExp (insert j s) = digit j 1 + tailExp s := Finset.sum_insert hj
    rw [hh, Finsupp.add_apply, ih]
    by_cases hij : i = j
    · subst i
      simp [hj]
    · simp [Finsupp.single_apply, hij, Ne.symm hij]

theorem tailExp_support {n : ℕ} (s : Finset (Fin n)) : (tailExp s).support = s := by
  classical
  ext i
  by_cases h : i ∈ s <;> simp [Finsupp.mem_support_iff, tailExp_apply, h]

def tailPoly {n : ℕ} (s : Finset (Fin n)) : Poly n := ∏ i ∈ s, X i

theorem tailPoly_asMono {n : ℕ} (s : Finset (Fin n)) : tailPoly s = monomial (tailExp s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tailPoly, tailExp, MvPolynomial.monomial_zero']
  | @insert i s hi ih =>
    have hh : tailExp (insert i s) = digit i 1 + tailExp s := Finset.sum_insert hi
    rw [tailPoly, Finset.prod_insert hi, ← tailPoly, ih, hh]
    change monomial (digit i 1) (1 : F2) * monomial (tailExp s) 1 = _
    simp [MvPolynomial.monomial_mul]

theorem boolGen_ne_zero {n : ℕ} (x : Fin n) : booleanGenerator x ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.coeff (digit x 2)) h
  have hne : digit x 1 ≠ digit x 2 := by
    intro heq
    have hh := congrArg (fun e : Exp n => e x) heq
    simp at hh
  change MvPolynomial.coeff (digit x 2) ((X x : Poly n)^2 + monomial (digit x 1) 1) = 0 at h'
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_add] at h'
  simp only [MvPolynomial.coeff_monomial, if_pos rfl, if_neg hne, add_zero] at h'
  exact one_ne_zero h'

def blockPoly {n : ℕ} (x y : Fin n) (A S : Finset (Fin n)) : Poly n :=
  booleanGenerator x * tailPoly A + booleanGenerator y * tailPoly S

theorem blockPoly_booleanZero {n : ℕ} (x y : Fin n) (A S : Finset (Fin n)) :
    booleanZero (blockPoly x y A S) := by
  intro q
  simp [blockPoly, map_add, map_mul, clauseGenerator_eval_zero]

private theorem boolGen_degree_le {n : ℕ} (i : Fin n) : (booleanGenerator i).totalDegree ≤ 2 := by
  unfold booleanGenerator
  calc
    _ ≤ max ((X i : Poly n)^2).totalDegree (X i : Poly n).totalDegree :=
      MvPolynomial.totalDegree_add _ _
    _ = 2 := by simp

private theorem tailPoly_degree_le {n : ℕ} (s : Finset (Fin n)) : (tailPoly s).totalDegree ≤ s.card := by
  unfold tailPoly
  have h := MvPolynomial.totalDegree_finsetProd s (fun i => (X i : Poly n))
  simpa using h

theorem blockPoly_degree_le {n : ℕ} (x y : Fin n) (A S : Finset (Fin n)) :
    (blockPoly x y A S).totalDegree ≤ 2 + max A.card S.card := by
  unfold blockPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (boolGen_degree_le x) ((tailPoly_degree_le A).trans (le_max_left _ _)))
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (boolGen_degree_le y) ((tailPoly_degree_le S).trans (le_max_right _ _)))

private def projection {n : ℕ} (x : Fin n) (A : Finset (Fin n)) (q : ↥A → F2) : Poly n →ₐ[F2] Poly n :=
  MvPolynomial.aeval fun i => if i = x then X x else C (cubePoint A q i)

private theorem proj_generator {n : ℕ} (x : Fin n) (A : Finset (Fin n)) (q : ↥A → F2) (i : Fin n) :
    projection x A q (booleanGenerator i) = if i = x then booleanGenerator x else 0 := by
  classical
  by_cases hi : i = x
  · subst i
    simp [projection, booleanGenerator, map_pow, map_add]
  · rw [if_neg hi, booleanGenerator, map_add, map_pow]
    simp only [projection, MvPolynomial.aeval_X, if_neg hi]
    rw [← map_pow, ← map_add, f2_sq, CharTwo.add_self_eq_zero, map_zero]

private theorem proj_then_zero {n : ℕ} (x : Fin n) (A : Finset (Fin n)) (hx : x ∉ A) (q : ↥A → F2) :
    (MvPolynomial.eval (0 : Fin n → F2)).comp (projection x A q).toRingHom = MvPolynomial.eval (cubePoint A q) := by
  classical
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [projection, MvPolynomial.algebraMap_eq]
  · intro i
    by_cases hi : i = x
    · subst i
      simp [projection, cubePoint, hx]
    · simp [projection, hi]

theorem blockPoly_nonzero {n : ℕ} (x y : Fin n) (A S : Finset (Fin n))
    (hyx : y ≠ x) (hx : x ∉ A) : blockPoly x y A S ≠ 0 := by
  classical
  let φ := projection x A (1 : ↥A → F2)
  have hTail : φ (tailPoly A) = 1 := by
    rw [tailPoly, map_prod]
    apply Finset.prod_eq_one
    intro i hi
    have hix : i ≠ x := fun h => hx (h ▸ hi)
    simp [φ, projection, hix, cubePoint, hi]
  intro h
  have hh := congrArg (fun p => φ p) h
  rw [blockPoly, map_add, map_mul, map_mul, map_zero] at hh
  have h₁ : φ (booleanGenerator x) = booleanGenerator x := by
    simp [φ, proj_generator]
  have h₂ : φ (booleanGenerator y) = 0 := by simp [φ, proj_generator, hyx]
  rw [h₁, h₂, hTail, mul_one, zero_mul, add_zero] at hh
  exact boolGen_ne_zero x hh

theorem projected_coefficient {n : ℕ} (x y : Fin n) (A S : Finset (Fin n))
    (hyx : y ≠ x) (hx : x ∉ A) (v : GateVector n)
    (hv : (∑ i, booleanGenerator i * v i) = blockPoly x y A S)
    (q : ↥A → F2) :
    MvPolynomial.eval (cubePoint A q) (v x) = MvPolynomial.eval (cubePoint A q) (tailPoly A) := by
  classical
  let φ := projection x A q
  have hterm := congrArg (fun p => φ p) hv
  rw [map_sum, blockPoly, map_add, map_mul, map_mul] at hterm
  have hsum : (∑ i : Fin n, φ (booleanGenerator i * v i)) =
      booleanGenerator x * φ (v x) := by
    rw [Finset.sum_eq_single x]
    · simp [map_mul, φ, proj_generator]
    · intro i _ hix
      simp [map_mul, φ, proj_generator, hix]
    · simp
  have hk : φ (booleanGenerator x) = booleanGenerator x := by simp [φ, proj_generator]
  have hl : φ (booleanGenerator y) = 0 := by simp [φ, proj_generator, hyx]
  rw [hsum, hk, hl, zero_mul, add_zero] at hterm
  have h := mul_left_cancel₀ (boolGen_ne_zero x) hterm
  have hh := congrArg (fun p => MvPolynomial.eval (0 : Fin n → F2) p) h
  change ((MvPolynomial.eval (0 : Fin n → F2)).comp φ.toRingHom) (v x) =
    ((MvPolynomial.eval (0 : Fin n → F2)).comp φ.toRingHom) (tailPoly A) at hh
  rw [proj_then_zero x A hx q] at hh
  exact hh

theorem decomposition_of_favorable {n : ℕ} {g : Gate n} {f : Poly n}
    (hg : (gatePair g).1 = f) (hz : booleanZero f) (hf : favorable f (gatePair g).2) :
    ∃ v : GateVector n, (∀ i, (gatePair g).2 i = (1 + f) * v i) ∧
      (∑ i, booleanGenerator i * v i) = f := by
  classical
  choose v hv using hf
  have hne : 1 + f ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (0 : Fin n → F2)) h
    rw [map_add, map_one, hz (0 : Fin n → F2), add_zero, map_zero] at he
    exact one_ne_zero he
  have hid := gatePair_boolean_identity g
  rw [hg] at hid
  simp only [hv] at hid
  refine ⟨v, hv, mul_left_cancel₀ hne ?_⟩
  calc
    _ = ∑ i : Fin n, booleanGenerator i * ((1 + f) * v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = f ^ 2 + f := hid
    _ = _ := by ring

end FavorableFrobenius

-- FavorableSharp
noncomputable section
open scoped BigOperators

namespace FavorableFrobenius

open MvPolynomial (X monomial coeff)

private abbrev mono {n : ℕ} (b : Exp n) : Poly n := monomial b 1

private theorem productCoeff_of_tail {n : ℕ} (A : Finset (Fin n)) (v : Poly n)
    (hv : ∀ q : ↥A → F2, MvPolynomial.eval (cubePoint A q) v =
      MvPolynomial.eval (cubePoint A q) (tailPoly A)) : ∃ b ∈ v.support, b.support = A := by
  classical
  have hTail := cube_moment A (tailPoly A)
  rw [tailPoly_asMono] at hTail
  have h1 : (∑ q : ↥A → F2, MvPolynomial.eval (cubePoint A q) (tailPoly A)) = 1 := by
    rw [tailPoly_asMono, hTail]
    simp [MvPolynomial.support_monomial, tailExp_support, MvPolynomial.coeff_monomial]
  by_contra! h
  have hz : (∑ b ∈ v.support, if b.support = A then v.coeff b else 0) = 0 :=
    Finset.sum_eq_zero (fun b hb => if_neg (h b hb))
  have hh := cube_moment A v
  simp only [hv, h1, hz] at hh
  exact one_ne_zero hh

private theorem gen_tail_monos {n : ℕ} (z : Fin n) (A : Finset (Fin n)) :
    booleanGenerator z * tailPoly A = mono (tailExp A + digit z 2) + mono (tailExp A + digit z 1) := by
  rw [booleanGenerator, tailPoly_asMono, add_mul, MvPolynomial.X_pow_eq_monomial]
  change mono (digit z 2) * mono (tailExp A) + mono (digit z 1) * mono (tailExp A) = _
  simp only [MvPolynomial.monomial_mul, one_mul, add_comm (digit z 2), add_comm (digit z 1)]

theorem forced_cross_monomial {n : ℕ} (x y : Fin n) (A S : Finset (Fin n))
    (hyx : y ≠ x) (hxA : x ∉ A) (hyA : y ∉ A) (hxS : x ∉ S) (hyS : y ∉ S)
    (hsep : Disjoint A S) (v : Poly n) (hv : ∃ b ∈ v.support, b.support = A) :
    ∃ b ∈ ((1 + blockPoly x y A S) * v).support, A.card + S.card + 1 ≤ weight b := by
  classical
  let elig : Exp n → Prop := fun b => b x = 0 ∧ ∀ j ∈ A, b j ≠ 0
  let Q := v.support.filter elig
  have hQ : Q.Nonempty := by
    obtain ⟨b, hb, hh⟩ := hv
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, Finsupp.notMem_support_iff.mp (by simpa [hh] using hxA),
      fun j hj => Finsupp.mem_support_iff.mp (hh ▸ hj)⟩⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Q hQ (fun b : Exp n => b y)
  have hxe : e x = 0 := (Finset.mem_filter.mp he).2.1
  have hae : ∀ j ∈ A, e j ≠ 0 := (Finset.mem_filter.mp he).2.2
  have high_missing (b : Exp n) (hb : elig b) (hby : e y < b y) : v.coeff b = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hbs
    have hh : b y ≤ Q.sup (fun k : Exp n => k y) :=
      Finset.le_sup (s := Q) (f := fun k : Exp n => k y) (b := b) (Finset.mem_filter.mpr ⟨hbs, hb⟩)
    rw [hmax] at hh
    omega
  let s₂ := tailExp S + digit y 2
  let s₁ := tailExp S + digit y 1
  let b := e + s₂
  have hsx (t : ℕ) : (tailExp S + digit y t) x = 0 := by
    simp [Finsupp.add_apply, tailExp_apply, hxS, Finsupp.single_apply, Ne.symm hyx]
  have hsy (t : ℕ) : (tailExp S + digit y t) y = t := by
    simp [Finsupp.add_apply, tailExp_apply, hyS]
  have hsa (t : ℕ) (j : Fin n) (hj : j ∈ A) : (tailExp S + digit y t) j = 0 := by
    have hjs : j ∉ S := fun h => Finset.disjoint_left.mp hsep hj h
    have hjy : j ≠ y := fun h => hyA (h ▸ hj)
    simp [Finsupp.add_apply, tailExp_apply, hjs, Finsupp.single_apply, hjy]
  have hbx : b x = 0 := by simp only [b, s₂, Finsupp.add_apply, hxe, hsx, add_zero]
  have hby : b y = e y + 2 := by simp only [b, s₂, Finsupp.add_apply, hsy]
  have hba (j : Fin n) (hj : j ∈ A) : b j = e j := by
    rw [show b j = e j + (tailExp S + digit y 2) j by rw [Finsupp.add_apply], hsa 2 j hj, add_zero]
  have hnormal : v.coeff b = 0 := high_missing b ⟨hbx, fun j hj => hba j hj ▸ hae j hj⟩ (by omega)
  have hleft (t : ℕ) (ht : 0 < t) : coeff b (mono (tailExp A + digit x t) * v) = 0 := by
    rw [MvPolynomial.coeff_monomial_mul']
    have hnot : ¬tailExp A + digit x t ≤ b := by
      intro hh
      have hh' := hh x
      simp [Finsupp.add_apply, tailExp_apply, hxA, hbx] at hh'
      omega
    rw [if_neg hnot]
  have hbottom : coeff b (mono s₁ * v) = 0 := by
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]
      let w := b - s₁
      have hw : w + s₁ = b := tsub_add_cancel_of_le hle
      have hwx := congrArg (fun d : Exp n => d x) hw
      have hwy := congrArg (fun d : Exp n => d y) hw
      have hwz : w x = 0 := by simpa [Finsupp.add_apply, s₁, hsx, hbx] using hwx
      have hwaa (j : Fin n) (hj : j ∈ A) : w j = e j := by
        have hww := congrArg (fun d : Exp n => d j) hw
        simpa [Finsupp.add_apply, s₁, hsa 1 j hj, hba j hj] using hww
      have hyw : e y < w y := by
        simp only [Finsupp.add_apply, s₁, hsy, hby] at hwy
        omega
      exact high_missing w ⟨hwz, fun j hj => hwaa j hj ▸ hae j hj⟩ hyw
    · rfl
  have htop : coeff b (mono s₂ * v) = v.coeff e := by
    rw [show b = s₂ + e from add_comm e s₂, MvPolynomial.coeff_monomial_mul, one_mul]
  have hc : coeff b ((1 + blockPoly x y A S) * v) = v.coeff e := by
    simp only [blockPoly, gen_tail_monos, add_mul, one_mul, MvPolynomial.coeff_add]
    change v.coeff b + ((coeff b (mono (tailExp A + digit x 2) * v) +
      coeff b (mono (tailExp A + digit x 1) * v)) +
      (coeff b (mono s₂ * v) + coeff b (mono s₁ * v))) = v.coeff e
    rw [hnormal, hleft 2 (by omega), hleft 1 (by omega), hbottom, htop]
    simp
  refine ⟨b, MvPolynomial.mem_support_iff.mpr ?_, ?_⟩
  · rw [hc]
    exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp he).1
  · let T := insert y (A ∪ S)
    have hyT : y ∉ A ∪ S := by simp [hyA, hyS]
    have hcard : T.card = A.card + S.card + 1 := by
      rw [show T = insert y (A ∪ S) from rfl, Finset.card_insert_of_notMem hyT,
        Finset.card_union_of_disjoint hsep]
    have hp (j : Fin n) (hj : j ∈ T) : 0 < b j := by
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        omega
      · rcases Finset.mem_union.mp h with ha | hs
        · rw [hba j ha]
          exact Nat.pos_of_ne_zero (hae j ha)
        · have hsj : tailExp S j = 1 := by simp [tailExp_apply, hs]
          simp only [b, s₂, Finsupp.add_apply, hsj]
          omega
    rw [← hcard]
    calc
      T.card = ∑ _ ∈ T, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ T, (b j + 1) / 2 := Finset.sum_le_sum (fun j hj => by have := hp j hj; omega)
      _ ≤ weight b := by
        change _ ≤ ∑ j : Fin n, (b j + 1) / 2
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => Nat.zero_le _)

theorem blockPoly_favorable_lower {n : ℕ} (x y : Fin n) (A S : Finset (Fin n))
    (hyx : y ≠ x) (hxA : x ∉ A) (hyA : y ∉ A) (hxS : x ∉ S) (hyS : y ∉ S)
    (hsep : Disjoint A S) (g : Gate n) (hg : (gatePair g).1 = blockPoly x y A S)
    (hf : favorable (blockPoly x y A S) (gatePair g).2) : A.card + S.card + 2 ≤ syntaxDegree g := by
  obtain ⟨v, hv, hsum⟩ := decomposition_of_favorable hg (blockPoly_booleanZero x y A S) hf
  have hcov := productCoeff_of_tail A (v x) (projected_coefficient x y A S hyx hxA v hsum)
  obtain ⟨e, he, hw⟩ := forced_cross_monomial x y A S hyx hxA hyA hxS hyS hsep (v x) hcov
  rw [← hv x] at he
  have h := exact_gate_support g x e he
  change weight e + 1 ≤ syntaxDegree g at h
  omega

private def leftHead (D : ℕ) (hD : 2 ≤ D) : Fin (2 * D - 2) := ⟨0, by omega⟩
private def rightHead (D : ℕ) (hD : 2 ≤ D) : Fin (2 * D - 2) := ⟨D - 1, by omega⟩
private def leftIndex (D : ℕ) (hD : 2 ≤ D) (j : Fin (D - 2)) : Fin (2 * D - 2) :=
  ⟨j.val + 1, by have := j.isLt; omega⟩
private def rightIndex (D : ℕ) (hD : 2 ≤ D) (j : Fin (D - 2)) : Fin (2 * D - 2) :=
  ⟨D + j.val, by have := j.isLt; omega⟩

private theorem leftInjective (D : ℕ) (hD : 2 ≤ D) : Function.Injective (leftIndex D hD) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp [leftIndex] at h'
  omega

private theorem rightInjective (D : ℕ) (hD : 2 ≤ D) : Function.Injective (rightIndex D hD) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp [rightIndex] at h'
  omega

private theorem witness_blocks (D : ℕ) (hD : 2 ≤ D) :
    ∃ (x y : Fin (2 * D - 2)) (A S : Finset (Fin (2 * D - 2))),
      y ≠ x ∧ x ∉ A ∧ y ∉ A ∧ x ∉ S ∧ y ∉ S ∧ Disjoint A S ∧
      A.card = D - 2 ∧ S.card = D - 2 ∧ frobeniusWitness D hD = blockPoly x y A S := by
  classical
  let x := leftHead D hD
  let y := rightHead D hD
  let A : Finset (Fin (2 * D - 2)) := Finset.univ.image (leftIndex D hD)
  let S : Finset (Fin (2 * D - 2)) := Finset.univ.image (rightIndex D hD)
  refine ⟨x,y,A,S,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have h' := congrArg Fin.val h
    change D - 1 = 0 at h'
    omega
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hh := congrArg Fin.val hj
    change j.val + 1 = 0 at hh
    omega
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hh := congrArg Fin.val hj
    change j.val + 1 = D - 1 at hh
    have := j.isLt
    omega
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hh := congrArg Fin.val hj
    change D + j.val = 0 at hh
    omega
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hh := congrArg Fin.val hj
    change D + j.val = D - 1 at hh
    omega
  · apply Finset.disjoint_left.mpr
    intro i hA hS
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hS
    have hh := congrArg Fin.val (ha.trans hb.symm)
    change a.val + 1 = D + b.val at hh
    have := a.isLt
    omega
  · simp [A, Finset.card_image_of_injective _ (leftInjective D hD)]
  · simp [S, Finset.card_image_of_injective _ (rightInjective D hD)]
  · unfold blockPoly tailPoly A S
    rw [Finset.prod_image (leftInjective D hD).injOn, Finset.prod_image (rightInjective D hD).injOn]
    rfl

theorem exact_worst_complete : ExactWorstDegreeStatement := by
  intro D hD
  constructor
  · intro n f _ hz hd
    exact favorable_bounded hD f hz hd
  · obtain ⟨x,y,A,S,hyx,hxA,hyA,hxS,hyS,hsep,hA,hS,hf⟩ := witness_blocks D hD
    dsimp only
    rw [hf]
    have hn := blockPoly_nonzero x y A S hyx hxA
    have hz := blockPoly_booleanZero x y A S
    have hd := blockPoly_degree_le x y A S
    have hd' : (blockPoly x y A S).totalDegree ≤ D := by rw [hA, hS, max_self] at hd; omega
    have hlo (g : Gate (2 * D - 2)) (hg : (gatePair g).1 = blockPoly x y A S)
        (hF : favorable (blockPoly x y A S) (gatePair g).2) : 2 * D - 2 ≤ syntaxDegree g := by
      have hh := blockPoly_favorable_lower x y A S hyx hxA hyA hxS hyS hsep g hg hF
      rw [hA, hS] at hh
      omega
    obtain ⟨g,hg,hF,hG⟩ := favorable_bounded hD (blockPoly x y A S) hz hd'
    exact ⟨hn,hz,hd',⟨g,hg,hF,le_antisymm hG (hlo g hg hF)⟩,hlo⟩

end FavorableFrobenius

theorem solution : FavorableFrobenius.ExactWorstDegreeStatement := FavorableFrobenius.exact_worst_complete

#print axioms solution
