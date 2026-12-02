-- Prove2me | solution 1 for Full.frobenius_zero_output_exact_degree_filtration
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T10:17:05.010296+00:00
-- url     : https://prove2.me/submissions/1ef586a6-a354-4481-b939-2fa3ccce2c6d

import Definitions.hex_0e.hex_0e.Def_FrobeniusZeroOutputExactDegreeFiltration
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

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

theorem solution : FrobeniusZeroOutputExactDegreeFiltration.FullStatement :=
  FrobeniusZeroOutputExactDegreeFiltration.complete_filtration

#print axioms solution
