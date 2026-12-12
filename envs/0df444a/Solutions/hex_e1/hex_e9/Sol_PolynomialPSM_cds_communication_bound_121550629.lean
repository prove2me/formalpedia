-- Prove2me | solution 1 for PolynomialPSM.cds_communication_bound_121550629
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-12T21:24:44.575888+00:00
-- url     : https://prove2.me/submissions/d91de8f1-6d03-4b84-b310-cc4ffbf4e51b

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients
import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A numerical CDS bound from the polynomial PSM construction

Adapted from Henry Yuen's accepted Prove2.me solutions, December 2026.
https://prove2.me/missions/Polynomial-size_perfect_PSM%2C_CDS%2C_and_one-time_garbling

The prior proofs use existential quantifiers for polynomial degrees.
This version keeps the witnesses explicit through the same constructions.
The final step passes from a natural power of 2n+2 to the real power of n
used in the Perfect CDS Communication Exponent campaign.
-/


open scoped BigOperators
namespace PolynomialPSM

abbrev QuadraticAt (C : ℕ) : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (f : Bits n → Bool),
    ∃ (r : ℕ) (answer : Fin r → (Fin r → QuadraticTable n) → ZMod 2)
      (last : (Fin r → QuadraticTable n) → ZMod 2),
      0 < r ∧ r ≤ C * (Nat.log2 n + 1) ∧
        ∀ x tape, (∑ j, answer j (shiftBlock x j tape)) + last tape =
          (if f x then 1 else 0)

abbrev OneSidedAt (C degree : ℕ) : Prop :=
  ∀ (n precision : ℕ) (f : Bits n → Bool),
    ∃ p : Protocol (Fin n),
      (∀ x, 2 ^ precision * p.errorCount f x ≤ 2 ^ p.seedBits) ∧
      (∀ x y, f x = false → f y = false →
        2 ^ precision * p.distanceCount x y ≤ 2 ^ p.seedBits) ∧
      p.communication ≤ C * (n + precision + 1) ^ degree ∧
      p.seedBits ≤ C * (n + precision + 1) ^ degree

abbrev PerfectAt (C degree : ℕ) : Prop :=
  ∀ (n : ℕ) (f : Bits n → Bool),
    ∃ p : Protocol (Fin n), p.Correct f ∧ p.Private f ∧
      p.communication ≤ C * (n + 1) ^ degree ∧ p.seedBits ≤ C * (n + 1) ^ degree

def composedDegree (d : ℕ) : ℕ := d + (d + 1) * d + 1 + 4
def composedCoefficient (C d : ℕ) : ℕ :=
  let first := C * 9 ^ d
  let second := C * (first + 9) ^ d
  4 * (first + 2 * second + 1)

abbrev DisclosureAt (C degree : ℕ) : Prop :=
  ∀ (a b : ℕ) (g : Bits a → Bits b → Bool),
    ∃ p : CDSProtocol a b, p.Valid g ∧
      p.aliceBits + p.bobBits ≤ C * (a + b + 2) ^ degree ∧
      p.seedBits ≤ C * (a + b + 2) ^ degree

end PolynomialPSM


section
open scoped BigOperators
open Finset

namespace PolynomialPSM.BooleanCube

abbrev Bit := ZMod 2
abbrev Cube (ι : Type) := ι → Bit
abbrev CubeFn (ι : Type) := Cube ι → Bit

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

def monomial {ι : Type} (s : Finset ι) : CubeFn ι := fun x => ∏ i ∈ s, x i

/-- A multilinear degree bound on a Boolean cube. -/
def degree (ι : Type) (d : ℕ) : Submodule Bit (CubeFn ι) :=
  Submodule.span Bit (Set.range (fun s : {s : Finset ι // s.card ≤ d} => monomial s.val))

theorem monomial_mem {ι : Type} {d : ℕ} (s : Finset ι) (hs : s.card ≤ d) :
    monomial s ∈ degree ι d := Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem degree_mono {ι : Type} {d e : ℕ} (h : d ≤ e) : degree ι d ≤ degree ι e := by
  apply Submodule.span_mono
  rintro _ ⟨s, rfl⟩
  exact ⟨⟨s.val, s.property.trans h⟩, rfl⟩

theorem constant_mem {ι : Type} (c : Bit) (d : ℕ) : (fun _ : Cube ι => c) ∈ degree ι d := by
  rw [show (fun _ : Cube ι => c) = c • monomial (∅ : Finset ι) by
    funext x; simp [monomial, smul_eq_mul]]
  exact (degree ι d).smul_mem c (monomial_mem ∅ (by simp))

theorem coordinate_mem {ι : Type} (i : ι) : (fun x : Cube ι => x i) ∈ degree ι 1 := by
  rw [show (fun x : Cube ι => x i) = monomial {i} by funext x; simp [monomial]]
  exact monomial_mem {i} (by simp)

theorem monomial_eq_ite {ι : Type} (s : Finset ι) (x : Cube ι) :
    monomial s x = if ∀ i ∈ s, x i = 1 then 1 else 0 := by
  classical
  by_cases hs : ∀ i ∈ s, x i = 1
  · simp only [monomial, if_pos hs, prod_eq_one hs]
  · rw [if_neg hs]
    push Not at hs
    obtain ⟨i, hi, hx⟩ := hs
    have hz : x i = 0 := (bit_cases (x i)).resolve_right hx
    exact prod_eq_zero hi hz

theorem monomial_mul {ι : Type} [DecidableEq ι] (s t : Finset ι) :
    monomial s * monomial t = monomial (s ∪ t) := by
  classical
  funext x
  have hUnion : (∀ i ∈ s ∪ t, x i = 1) ↔ (∀ i ∈ s, x i = 1) ∧ (∀ i ∈ t, x i = 1) := by
    simp only [mem_union, or_imp, forall_and]
  rw [Pi.mul_apply, monomial_eq_ite, monomial_eq_ite, monomial_eq_ite]
  by_cases hs : ∀ i ∈ s, x i = 1
  · by_cases ht : ∀ i ∈ t, x i = 1
    · rw [if_pos hs, if_pos ht, if_pos (hUnion.mpr ⟨hs, ht⟩), one_mul]
    · rw [if_pos hs, if_neg ht, if_neg (fun h => ht (hUnion.mp h).2), mul_zero]
  · rw [if_neg hs, if_neg (fun h => hs (hUnion.mp h).1), zero_mul]

section Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem exists_coefficients {d : ℕ} {g : CubeFn ι} (hg : g ∈ degree ι d) :
    ∃ c : {s : Finset ι // s.card ≤ d} → Bit, (∑ s, c s • monomial s.val) = g :=
  (Submodule.mem_span_range_iff_exists_fun Bit).mp hg

theorem mul_mem {d e : ℕ} {f g : CubeFn ι} (hf : f ∈ degree ι d) (hg : g ∈ degree ι e) :
    f * g ∈ degree ι (d + e) := by
  obtain ⟨a, rfl⟩ := exists_coefficients hf
  obtain ⟨b, rfl⟩ := exists_coefficients hg
  rw [sum_mul]
  apply Submodule.sum_mem
  intro s _
  rw [mul_sum]
  apply Submodule.sum_mem
  intro t _
  have hs : (s.val ∪ t.val).card ≤ d + e :=
    (card_union_le _ _).trans (Nat.add_le_add s.property t.property)
  have h : (a s • monomial s.val) * (b t • monomial t.val) =
      (a s * b t) • monomial (s.val ∪ t.val) := by
    rw [← monomial_mul]
    funext x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact (degree ι (d + e)).smul_mem _ (monomial_mem _ hs)

theorem prod_mem {κ : Type} (s : Finset κ) (g : κ → CubeFn ι) (d : ℕ)
    (h : ∀ i ∈ s, g i ∈ degree ι d) : (∏ i ∈ s, g i) ∈ degree ι (d * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, Nat.mul_zero]
    exact constant_mem (ι := ι) 1 0
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact mul_mem (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

private def project (s : Finset ι) (x : Cube ι) : Cube s := fun i => x i

private def extend (s : Finset ι) (a : Cube s) : Cube ι :=
  fun i => if hi : i ∈ s then a ⟨i, hi⟩ else 0

private theorem indicator_mem (s : Finset ι) (a : Cube s) :
    (fun x => if project s x = a then (1 : Bit) else 0) ∈ degree ι s.card := by
  classical
  let g (i : s) : CubeFn ι := (fun _ => 1 + a i) + fun x => x i
  have h gIndex : g gIndex ∈ degree ι 1 :=
    (degree ι 1).add_mem (constant_mem _ _) (coordinate_mem _)
  have hprod := prod_mem (Finset.univ : Finset s) g 1 (fun i _ => h i)
  have heq : (∏ i, g i) = fun x => if project s x = a then 1 else 0 := by
    funext x
    simp only [prod_apply, g, Pi.add_apply]
    by_cases hsame : project s x = a
    · rw [if_pos hsame]
      apply prod_eq_one
      intro i _
      have hv : x i = a i := congrFun hsame i
      rw [hv, add_assoc, ZModModule.add_self, add_zero]
    · rw [if_neg hsame]
      have hne : ∃ i, x (i : s) ≠ a i := by
        by_contra he
        push Not at he
        exact hsame (funext he)
      obtain ⟨i, hi⟩ := hne
      apply prod_eq_zero (mem_univ i)
      rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (a i) with ha | ha <;>
        simp [hx, ha] at hi ⊢ <;> decide
  rw [heq] at hprod
  simpa using hprod

/-- A function of the coordinates in `s` has multilinear degree at most `s.card`. -/
theorem degree_of_depends (s : Finset ι) (g : CubeFn ι)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) : g ∈ degree ι s.card := by
  classical
  have hsum : (∑ a : Cube s, g (extend s a) • (fun x => if project s x = a then (1 : Bit) else 0)) = g := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single (project s x)]
    · rw [if_pos (rfl : project s x = project s x)]
      exact hg _ _ (fun i hi => by simp [project, extend, hi])
    · intro a _ ha
      exact if_neg ha.symm
    · simp
  rw [← hsum]
  exact Submodule.sum_mem _ fun a _ => (degree ι s.card).smul_mem _ (indicator_mem s a)

theorem degree_card (g : CubeFn ι) : g ∈ degree ι (Fintype.card ι) := by
  simpa using degree_of_depends univ g (fun x y h => congrArg g (funext fun i => h i (mem_univ i)))

private theorem sum_monomial_eq_zero (s : Finset ι) (hs : s.card < Fintype.card ι) :
    (∑ x : Cube ι, monomial s x) = 0 := by
  have hlt : s.card < (univ : Finset ι).card := by simpa using hs
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  let e := Equiv.funSplitAt i Bit
  let g (x : Bit × ({j : ι // j ≠ i} → Bit)) := monomial s (e.symm (0, x.2))
  have hd : ∀ x, monomial s x = g (e x) := by
    intro x
    unfold monomial g
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hji]
  calc
    _ = ∑ x, g x := Fintype.sum_equiv e _ _ hd
    _ = 0 := by
      rw [Fintype.sum_prod_type_right]
      apply sum_eq_zero
      intro x _
      simp only [g, sum_const, card_univ, ZMod.card, two_nsmul, ZModModule.add_self]

/-- A polynomial of degree below the dimension sums to zero on the cube. -/
theorem sum_eq_zero {d : ℕ} (h : d < Fintype.card ι) {g : CubeFn ι} (hg : g ∈ degree ι d) :
    (∑ x : Cube ι, g x) = 0 := by
  obtain ⟨c, rfl⟩ := exists_coefficients hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [← mul_sum, sum_monomial_eq_zero s.val (s.property.trans_lt h), mul_zero]

end Finite
end PolynomialPSM.BooleanCube
end

section
namespace PolynomialPSM

theorem fiberCount_equiv {α β γ : Type} [Fintype α] (f : α → β) (e : β ≃ γ)
    (t : γ) : fiberCount (fun x => e (f x)) t = fiberCount f (e.symm t) := by
  classical
  unfold fiberCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact e.eq_symm_apply.symm

/-- A bijection of uniform seed spaces preserving sampled values preserves their law. -/
theorem fiberCount_eq_of_equiv {α β γ : Type} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) (e : α ≃ β) (h : ∀ a, f a = g (e a)) (c : γ) :
    fiberCount f c = fiberCount g c := by
  classical
  unfold fiberCount
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (e.subtypeEquiv (fun a => by simpa using congrArg (· = c) (h a)))

/-- Two finite samplers with the same law admit a bijection preserving their sampled values. -/
theorem exists_equiv_of_fiberCount_eq {α β γ : Type} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) (h : ∀ c, fiberCount f c = fiberCount g c) :
    ∃ e : α ≃ β, ∀ a, f a = g (e a) := by
  classical
  let onFiber (c : γ) : {a // f a = c} ≃ {b // g b = c} :=
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_subtype, fiberCount] using h c)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight onFiber).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a => ((onFiber (f a) ⟨a, rfl⟩).property).symm⟩

theorem sum_fiberCount {α β : Type} [Fintype α] [Fintype β] (f : α → β) :
    ∑ b, fiberCount f b = Fintype.card α := by
  classical
  simp only [fiberCount]
  rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset α) (Finset.univ : Finset β) f]
  simp

theorem fiberCount_eq_zero_iff {α β : Type} [Fintype α] (f : α → β) (b : β) :
    fiberCount f b = 0 ↔ ∀ a, f a ≠ b := by
  classical
  simp [fiberCount, Finset.filter_eq_empty_iff]

/-- The total variation distance scaled by the number of uniform seeds. -/
noncomputable def lawDistance {ρ τ : Type} [Fintype ρ] [Fintype τ]
    (f g : ρ → τ) : ℕ := ∑ t, (fiberCount f t - fiberCount g t)

theorem lawDistance_triangle {ρ τ : Type} [Fintype ρ] [Fintype τ]
    (f g h : ρ → τ) : lawDistance f h ≤ lawDistance f g + lawDistance g h := by
  unfold lawDistance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  omega

theorem lawDistance_eq_protocol {ι : Type} [Fintype ι] [DecidableEq ι] (p : Protocol ι)
    (x y : ι → Bool) : lawDistance (p.transcript x) (p.transcript y) = p.distanceCount x y := by
  unfold lawDistance Protocol.distanceCount
  exact congrArg (fun inst : Fintype ((i : ι) → Bits (p.messageBits i)) =>
    ∑ t ∈ @Finset.univ _ inst, (fiberCount (p.transcript x) t - fiberCount (p.transcript y) t))
    (Subsingleton.elim _ _)

private abbrev reindex {ι κ : Type} (p : Protocol ι) (e : κ ≃ ι) : Protocol κ where
  seedBits := p.seedBits
  messageBits i := p.messageBits (e i)
  encode i := p.encode (e i)
  decode t := p.decode (Equiv.piCongrLeft (fun i => Bits (p.messageBits i)) e t)

private theorem reindex_spec {ι κ : Type} [Fintype ι] [Fintype κ] (p : Protocol ι)
    (e : κ ≃ ι) (f : (ι → Bool) → Bool) (hc : p.Correct f) (hp : p.Private f) :
    (reindex p e).Correct (fun x => f (x ∘ e.symm)) ∧
      (reindex p e).Private (fun x => f (x ∘ e.symm)) ∧
      (reindex p e).communication = p.communication := by
  let transport := Equiv.piCongrLeft (fun i => Bits (p.messageBits i)) e
  have htrans (x : κ → Bool) (r : Bits p.seedBits) :
      (reindex p e).transcript x r = transport.symm (p.transcript (x ∘ e.symm) r) := by
    funext i
    simp [Protocol.transcript, reindex, transport, Function.comp_def]
  refine ⟨?_, ?_, e.sum_comp p.messageBits⟩
  · intro x r
    change p.decode (transport ((reindex p e).transcript x r)) = f (x ∘ e.symm)
    rw [htrans x r, Equiv.apply_symm_apply]
    exact hc _ _
  · intro x y heq t
    rw [show (reindex p e).transcript x = _ from funext (htrans x),
      show (reindex p e).transcript y = _ from funext (htrans y)]
    simp only [fiberCount_equiv]
    exact hp _ _ heq _

noncomputable def pack {ι : Type} [Fintype ι] (m : ι → ℕ) :
    ((i : ι) → Bits (m i)) ≃ Bits (∑ i, m i) := by
  let e : (Σ i, Fin (m i)) ≃ Fin (∑ i, m i) := Fintype.equivFinOfCardEq (by simp)
  exact {
    toFun := fun x j => x (e.symm j).1 (e.symm j).2
    invFun := fun y i j => y (e ⟨i, j⟩)
    left_inv := by
      intro x
      funext i j
      exact congrArg (fun t : Σ i, Fin (m i) => x t.1 t.2) (e.symm_apply_apply ⟨i, j⟩)
    right_inv := by
      intro y
      funext j
      simp }

/-- Grouping the secret and Alice's input into one message gives perfect one-bit CDS. -/
theorem cdsAt {C degree : ℕ} (h : PerfectAt C degree) : DisclosureAt C degree := by
  intro a b g
  let e : Fin (a + 1) ⊕ Fin b ≃ Fin (a + 1 + b) := finSumFinEquiv
  let g' (v : Fin (a + 1) ⊕ Fin b → Bool) : Bool :=
    v (.inl (Fin.last a)) && g (fun i => v (.inl i.castSucc)) (fun j => v (.inr j))
  let f (z : Bits (a + 1 + b)) := g' (z ∘ e)
  obtain ⟨base, hc, hp, hcomm, hseed⟩ := h (a + 1 + b) f
  let p := reindex base e
  have hf (v : Fin (a + 1) ⊕ Fin b → Bool) : f (v ∘ e.symm) = g' v := by
    unfold f
    congr 1
    funext i
    simp [Function.comp_def]
  obtain ⟨pc, pp, pcomm⟩ := reindex_spec base e f hc hp
  have correct : p.Correct g' := by simpa only [hf] using pc
  have privateView : p.Private g' := by simpa only [hf] using pp
  let m := p.messageBits
  let split := Equiv.sumPiEquivProdPi (fun i => Bits (m i))
  let packed := split.trans (Equiv.prodCongr (pack (m ∘ Sum.inl)) (pack (m ∘ Sum.inr)))
  let q : CDSProtocol a b := {
    seedBits := p.seedBits
    aliceBits := ∑ i : Fin (a + 1), m (.inl i)
    bobBits := ∑ j : Fin b, m (.inr j)
    alice := fun x s r => pack (m ∘ Sum.inl)
      (fun i => p.encode (.inl i) (Fin.snoc (α := fun _ => Bool) x s i) r)
    bob := fun y r => pack (m ∘ Sum.inr) (fun j => p.encode (.inr j) (y j) r)
    decode := fun _ _ l r => p.decode (packed.symm (l, r)) }
  let input (x : Bits a) (y : Bits b) (s : Bool) := Sum.elim (Fin.snoc (α := fun _ => Bool) x s) y
  have hinput (x : Bits a) (y : Bits b) (s : Bool) : g' (input x y s) = (s && g x y) := by
    simp [g', input]
  have hview (x : Bits a) (y : Bits b) (s : Bool) (r : Bits p.seedBits) :
      (q.alice x s r, q.bob y r) = packed (p.transcript (input x y s) r) := rfl
  have hsize : a + 1 + b + 1 = a + b + 2 := by omega
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y s r hg
    change p.decode (packed.symm (q.alice x s r, q.bob y r)) = s
    rw [hview, Equiv.symm_apply_apply, correct, hinput, hg, Bool.and_true]
  · intro x y hg t
    simp_rw [hview, fiberCount_equiv]
    apply privateView
    simp [hinput, hg]
  · have hs : q.aliceBits + q.bobBits = p.communication := by
      simp [q, Protocol.communication, m, Fintype.sum_sum_type]
    rw [hs, pcomm, ← hsize]
    exact hcomm
  · rw [← hsize]
    exact hseed

/-- The description labels and one label per input bit are a reordering of one PSM transcript. -/
theorem polynomialGarbling_of_polynomialPSM : HasPolynomialPSM → HasPolynomialGarbling := by
  rintro ⟨C, degree, h⟩
  refine ⟨2 * C, degree, ?_⟩
  intro s n eval
  let e : Fin s ⊕ Fin n ≃ Fin (s + n) := finSumFinEquiv
  let f (z : Bits (s + n)) := eval (fun i => z (e (.inl i))) (fun i => z (e (.inr i)))
  obtain ⟨base, hc, hp, hcomm, hseed⟩ := h (s + n) f
  let p := reindex base e
  obtain ⟨correct, privateView, pcomm⟩ := reindex_spec base e f hc hp
  let split := Equiv.sumPiEquivProdPi (fun i => Bits (p.messageBits i))
  let q : Garbling s n := {
    seedBits := p.seedBits
    programLabelBits i := p.messageBits (.inl i)
    inputLabelBits i := p.messageBits (.inr i)
    program c r i := p.encode (.inl i) (c i) r
    label i := p.encode (.inr i)
    evaluate a b := p.decode (split.symm (a, b)) }
  have hinput (c : Bits s) (x : Bits n) : f (Sum.elim c x ∘ e.symm) = eval c x := by
    simp [f, Function.comp_def]
  have hview (c : Bits s) (x : Bits n) (r : Bits p.seedBits) :
      q.view c x r = split (p.transcript (Sum.elim c x) r) := rfl
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c x r
    change p.decode (split.symm (q.view c x r)) = eval c x
    rw [hview, Equiv.symm_apply_apply, correct]
    exact hinput c x
  · intro c x c' x' heq t
    rw [show q.view c x = _ from funext (hview c x),
      show q.view c' x' = _ from funext (hview c' x')]
    simp only [fiberCount_equiv]
    apply privateView
    simpa only [hinput] using heq
  · have hs : (∑ i : Fin s, p.messageBits (.inl i)) + (∑ i : Fin n, p.messageBits (.inr i)) =
        p.communication := by
      simp [Protocol.communication, Fintype.sum_sum_type]
    change (∑ i : Fin s, p.messageBits (.inl i)) + 2 * (∑ i : Fin n, p.messageBits (.inr i)) ≤ _
    rw [mul_assoc]
    calc
      _ ≤ 2 * p.communication := by rw [← hs]; omega
      _ ≤ _ := by rw [show p.communication = base.communication from pcomm]; exact Nat.mul_le_mul_left 2 hcomm
  · change base.seedBits ≤ _
    rw [mul_assoc]
    omega

/-- A union bound gives one tape that succeeds on every input. Replacing the bad tapes
by that tape makes the decoder correct for every seed and bounds how many seeds change. -/
theorem replaceBadSeeds {α ρ : Type} [Fintype α] [Fintype ρ]
    (passes : α → ρ → Bool) (maxBad : ℕ)
    (herror : ∀ x, fiberCount (passes x) false ≤ maxBad)
    (hbudget : Fintype.card α * maxBad < Fintype.card ρ) :
    ∃ bad : Finset ρ, ∃ repair : ρ → ρ,
      bad.card ≤ Fintype.card α * maxBad ∧
      (∀ x r, passes x (repair r) = true) ∧
      (∀ r, r ∉ bad → repair r = r) := by
  classical
  let fails (x : α) : Finset ρ := Finset.univ.filter fun r => passes x r = false
  let bad : Finset ρ := Finset.univ.biUnion fails
  have hbad : bad.card ≤ Fintype.card α * maxBad := by
    calc
      bad.card ≤ ∑ x, (fails x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x : α, maxBad := by
        apply Finset.sum_le_sum
        intro x _
        have hsame : (fails x).card = fiberCount (passes x) false := by
          unfold fails fiberCount
          congr 1
          ext r
          simp
        rw [hsame]
        exact herror x
      _ = _ := by simp
  have hstrict : bad.card < (Finset.univ : Finset ρ).card := by
    simpa using hbad.trans_lt hbudget
  obtain ⟨good, _, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  have passes_of_not_mem (r : ρ) (hr : r ∉ bad) (x : α) : passes x r = true := by
    cases heq : passes x r with
    | true => rfl
    | false =>
      exfalso
      exact hr (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩⟩)
  let repair (r : ρ) := if r ∈ bad then good else r
  refine ⟨bad, repair, hbad, ?_, ?_⟩
  · intro x r
    by_cases hr : r ∈ bad
    · simpa [repair, hr] using passes_of_not_mem good hgood x
    · simpa [repair, hr] using passes_of_not_mem r hr x
  · intro r hr
    simp [repair, hr]

/-- If two samplers agree outside a set of seeds, the total variation count of their laws
is bounded by the cardinality of that set. -/
theorem distanceCount_le_of_agree_off {ρ β : Type} [Fintype ρ] [Fintype β]
    (f g : ρ → β) (bad : Finset ρ) (agree : ∀ r, r ∉ bad → f r = g r) :
    (∑ t, (fiberCount f t - fiberCount g t)) ≤ bad.card := by
  classical
  have bound (t : β) : fiberCount f t - fiberCount g t ≤
      (bad.filter fun r => f r = t).card := by
    have hsub : (Finset.univ.filter fun r => f r = t) ⊆
        (Finset.univ.filter fun r => g r = t) ∪ (bad.filter fun r => f r = t) := by
      intro r hr
      have hfr := (Finset.mem_filter.mp hr).2
      by_cases hbad : r ∈ bad
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hbad, hfr⟩))
      · have hgr := (agree r hbad).symm.trans hfr
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgr⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [fiberCount]
    omega
  calc
    _ ≤ ∑ t : β, (bad.filter fun r => f r = t).card := Finset.sum_le_sum fun t _ => bound t
    _ = bad.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter bad (Finset.univ : Finset β) f]
      simp

/-- Integer-mass version of the exact correction. When the original distribution has
dyadic probabilities, the correction has the same denominator. -/
theorem exactCorrection {α β : Type} [Fintype β] (count : α → β → ℕ) (envelope : β → ℕ)
    (copies seeds : ℕ) (allowed : β → Prop) (fallback : β) (hf : allowed fallback)
    (hcount : ∀ x, ∑ t, count x t = seeds) (hdom : ∀ x t, count x t ≤ envelope t)
    (hsupp : ∀ t, ¬ allowed t → envelope t = 0)
    (hbudget : ∑ t, copies * envelope t ≤ (copies + 1) * seeds) :
    ∃ common : β → ℕ, ∃ correction : α → β → ℕ,
      (∑ t, common t) = (copies + 1) * seeds ∧
      (∀ x, ∑ t, correction x t = seeds) ∧
      (∀ x t, copies * count x t + correction x t = common t) ∧
      (∀ t, ¬ allowed t → common t = 0) := by
  classical
  let extra := (copies + 1) * seeds - ∑ t, copies * envelope t
  let common (t : β) := copies * envelope t + if t = fallback then extra else 0
  let correction (x : α) (t : β) := common t - copies * count x t
  have mass : ∑ t, common t = (copies + 1) * seeds := by
    unfold common
    rw [Finset.sum_add_distrib]
    simp [extra, Nat.add_sub_of_le hbudget]
  have mixture (x : α) (t : β) : copies * count x t + correction x t = common t := by
    exact Nat.add_sub_of_le (le_trans (Nat.mul_le_mul_left copies (hdom x t)) (Nat.le_add_right ..))
  refine ⟨common, correction, mass, ?_, mixture, ?_⟩
  · intro x
    have hsum : (∑ t, copies * count x t) + (∑ t, correction x t) = (copies + 1) * seeds := by
      rw [← Finset.sum_add_distrib]
      simpa only [mixture] using mass
    rw [← Finset.mul_sum, hcount, Nat.add_mul, Nat.one_mul] at hsum
    exact Nat.add_left_cancel hsum
  · intro t ht
    have hne : t ≠ fallback := fun h => ht (h ▸ hf)
    simp [common, hsupp t ht, hne]

/-- Build a dominating mass for one output class from a representative transcript law. -/
theorem exactCorrection_of_distance {α β : Type} [Fintype α] [Fintype β]
    (count : α → β → ℕ) (anchor : α) (copies seeds distance : ℕ)
    (allowed : β → Prop) (fallback : β) (hf : allowed fallback)
    (hcount : ∀ x, ∑ t, count x t = seeds)
    (hdistance : ∀ x, ∑ t, (count x t - count anchor t) ≤ distance)
    (hsupport : ∀ x t, ¬ allowed t → count x t = 0)
    (hbudget : copies * (seeds + Fintype.card α * distance) ≤ (copies + 1) * seeds) :
    ∃ common : β → ℕ, ∃ correction : α → β → ℕ,
      (∑ t, common t) = (copies + 1) * seeds ∧
      (∀ x, ∑ t, correction x t = seeds) ∧
      (∀ x t, copies * count x t + correction x t = common t) ∧
      (∀ t, ¬ allowed t → common t = 0) := by
  let envelope (t : β) : ℕ := count anchor t + ∑ x, (count x t - count anchor t)
  have hdom (x : α) (t : β) : count x t ≤ envelope t := by
    have hx : count x t - count anchor t ≤ ∑ y, (count y t - count anchor t) :=
      Finset.single_le_sum (f := fun y => count y t - count anchor t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    dsimp [envelope]
    omega
  have hsupp (t : β) (ht : ¬ allowed t) : envelope t = 0 := by
    simp [envelope, fun x => hsupport x t ht]
  have hmass : ∑ t, envelope t ≤ seeds + Fintype.card α * distance := by
    change (∑ t, (count anchor t + ∑ x, (count x t - count anchor t))) ≤ _
    rw [Finset.sum_add_distrib, hcount anchor, Finset.sum_comm (f := fun t x => count x t - count anchor t)]
    apply Nat.add_le_add_left
    calc
      (∑ x, ∑ t, (count x t - count anchor t)) ≤ ∑ _x : α, distance :=
        Finset.sum_le_sum (fun x _ => hdistance x)
      _ = _ := by simp
  apply exactCorrection count envelope copies seeds allowed fallback hf hcount hdom hsupp
  rw [← Finset.mul_sum]
  exact (Nat.mul_le_mul_left copies hmass).trans hbudget

/-- Every probability law on a finite type with denominator `2^k` can be sampled using
exactly `k` fair bits. The proof counts the seeds assigned to each outcome. -/
theorem exists_fairSampler {β : Type} [Fintype β] (count : β → ℕ) (k : ℕ)
    (htotal : ∑ t, count t = 2 ^ k) :
    ∃ sample : Bits k → β, ∀ t, fiberCount sample t = count t := by
  classical
  let e : Bits k ≃ (Σ t, Fin (count t)) := Fintype.equivOfCardEq (by simp [Bits, htotal])
  refine ⟨fun r => (e r).1, ?_⟩
  intro t
  let toSigma := e.subtypeEquivOfSubtype (p := fun z => z.1 = t)
  let split (i : {i : β // i = t}) := Fin (count i.val)
  let toFin : {r : Bits k // (e r).1 = t} ≃ Fin (count t) :=
    toSigma.trans ((Equiv.subtypeSigmaEquiv (fun i => Fin (count i)) (· = t)).trans
      (Equiv.uniqueSigma split))
  unfold fiberCount
  rw [← Fintype.card_subtype (fun r : Bits k => (e r).1 = t)]
  simpa using Fintype.card_congr toFin

end PolynomialPSM
end

section
open scoped BigOperators

namespace PolynomialPSM
namespace Composition

private theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]

private theorem fiberCount_le_card {α β : Type} [Fintype α] (sample : α → β) (t : β) :
    fiberCount sample t ≤ Fintype.card α := by
  classical
  simpa only [fiberCount, Finset.card_univ] using
    Finset.card_filter_le (Finset.univ : Finset α) (fun r => sample r = t)

theorem fiberCount_kernel {α ρ τ : Type} [Fintype α] [Fintype ρ]
    (sample : α → ρ → τ) (t : τ) :
    fiberCount (fun r : α × ρ => sample r.1 r.2) t = ∑ a, fiberCount (sample a) t := by
  classical
  simp only [fiberCount, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.univ_product_univ,
    Finset.sum_product]

theorem fiberCount_map {ρ τ υ : Type} [Fintype ρ] [Fintype τ]
    (sample : ρ → τ) (map : τ → υ) (z : υ) : by
    classical
    exact fiberCount (map ∘ sample) z = ∑ t ∈ Finset.univ.filter (fun t => map t = z), fiberCount sample t := by
  classical
  simp only [fiberCount]
  rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset ρ) _ sample]
  simp

private theorem sum_sub_le {α : Type} (s : Finset α) (f g : α → ℕ) :
    (∑ a ∈ s, f a) - (∑ a ∈ s, g a) ≤ ∑ a ∈ s, (f a - g a) := by
  apply Nat.sub_le_iff_le_add.mpr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _ => by omega)

theorem lawDistance_map_le {ρ τ υ : Type} [Fintype ρ] [Fintype τ] [Fintype υ]
    (f g : ρ → τ) (map : τ → υ) : lawDistance (map ∘ f) (map ∘ g) ≤ lawDistance f g := by
  classical
  unfold lawDistance
  simp_rw [fiberCount_map]
  calc
    _ ≤ ∑ z, ∑ t ∈ Finset.univ.filter (fun t => map t = z),
          (fiberCount f t - fiberCount g t) := Finset.sum_le_sum fun _ _ => sum_sub_le _ _ _
    _ = _ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp

private theorem lawDistance_kernel_le {α ρ τ : Type} [Fintype α] [Fintype ρ] [Fintype τ]
    (f g : α → ρ → τ) : lawDistance (fun r : α × ρ => f r.1 r.2) (fun r => g r.1 r.2) ≤
      ∑ a, lawDistance (f a) (g a) := by
  unfold lawDistance
  simp_rw [fiberCount_kernel]
  refine (Finset.sum_le_sum ?_).trans_eq Finset.sum_comm
  exact fun _ _ => sum_sub_le _ _ _

private theorem lawDistance_le_card {ρ τ : Type} [Fintype ρ] [Fintype τ] (f g : ρ → τ) :
    lawDistance f g ≤ Fintype.card ρ := by
  unfold lawDistance
  rw [← sum_fiberCount f]
  exact Finset.sum_le_sum fun _ _ => Nat.sub_le ..

private theorem lawDistance_comm {ρ τ : Type} [Fintype ρ] [Fintype τ] (f g : ρ → τ) :
    lawDistance f g = lawDistance g f := by
  have h (t : τ) : (fiberCount f t - fiberCount g t) + fiberCount g t =
      (fiberCount g t - fiberCount f t) + fiberCount f t := by omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => h t)
  simpa only [Finset.sum_add_distrib, sum_fiberCount, Nat.add_right_cancel_iff, lawDistance] using hs

theorem lawDistance_addSeed {α ρ τ : Type} [Fintype α] [Fintype ρ] [Fintype τ] (f g : α → τ) :
    lawDistance (fun r : α × ρ => (f r.1, r.2)) (fun r => (g r.1, r.2)) =
      Fintype.card ρ * lawDistance f g := by
  classical
  have h (h : α → τ) (t : τ) (r : ρ) :
      fiberCount (fun a : α × ρ => (h a.1, a.2)) (t, r) = fiberCount h t := by
    rw [fiberCount_kernel (fun a (s : ρ) => (h a, s))]
    have hrow (a : α) : fiberCount (fun s : ρ => (h a, s)) (t, r) = if h a = t then 1 else 0 := by
      by_cases he : h a = t <;> simp [fiberCount, Prod.mk.injEq, he]
      have hs : (Finset.univ.filter fun s : ρ => s = r) = {r} := by ext; simp
      simp [hs]
    simp_rw [hrow, fiberCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [lawDistance, Fintype.sum_prod_type, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mul_sum, Nat.cast_id]

private theorem sum_bound_on_good {α : Type} [Fintype α] (ok : α → Bool)
    (cost : α → ℕ) (good cap : ℕ) (hgood : ∀ a, ok a = true → cost a ≤ good)
    (hcap : ∀ a, cost a ≤ cap) :
    (∑ a, cost a) ≤ Fintype.card α * good + cap * fiberCount ok false := by
  classical
  have h (a : α) : cost a ≤ good + (if ok a = false then cap else 0) := by
    cases ha : ok a with
    | false => simpa using (hcap a).trans (Nat.le_add_left cap good)
    | true => simpa [ha] using hgood a ha
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  simp [Finset.sum_add_distrib, Finset.sum_ite, fiberCount, Nat.mul_comm]
  left
  congr 1
  ext a
  simp

private theorem lawDistance_kernel_bound {α ρ τ : Type} [Fintype α] [Fintype ρ] [Fintype τ]
    (sample : α → ρ → τ) (anchor : ρ → τ) (ok : α → Bool) (distance : ℕ)
    (h : ∀ a, ok a = true → lawDistance (sample a) anchor ≤ distance) :
    lawDistance (fun r : α × ρ => sample r.1 r.2) (fun r => anchor r.2) ≤
      Fintype.card α * distance + Fintype.card ρ * fiberCount ok false :=
  (lawDistance_kernel_le sample (fun _ => anchor)).trans
    (sum_bound_on_good ok _ distance _ h (fun a => lawDistance_le_card (sample a) anchor))

private noncomputable def wires {n : ℕ} (p : Protocol (Fin n)) :
    (Σ i, Fin (p.messageBits i)) ≃ Fin p.communication := Fintype.equivFinOfCardEq (by
  simp [Protocol.communication])

private noncomputable def virtual {n : ℕ} (p : Protocol (Fin n)) :
    ((i : Fin n) → Bits (p.messageBits i)) ≃ Bits p.communication :=
  (Equiv.piCurry (fun _ _ => Bool)).symm.trans (Equiv.piCongrLeft (fun _ => Bool) (wires p))

private noncomputable def secondTarget {n : ℕ} (p : Protocol (Fin n)) (v : Bits p.communication) : Bool :=
  !(p.decode ((virtual p).symm v))

/-- Compose on the first messages as virtual inputs. Each real sender can compute all
its virtual senders' bits and messages from its own input bit and the joint seed. -/
private theorem approximateComposition {n : ℕ} (p : Protocol (Fin n))
    (q : Protocol (Fin p.communication)) (f : Bits n → Bool) (e₁ d₁ e₂ d₂ : ℕ)
    (he₁ : ∀ x, p.errorCount f x ≤ e₁)
    (hd₁ : ∀ x y, f x = false → f y = false → p.distanceCount x y ≤ d₁)
    (he₂ : ∀ x, q.errorCount (secondTarget p) x ≤ e₂)
    (hd₂ : ∀ x y, secondTarget p x = false → secondTarget p y = false → q.distanceCount x y ≤ d₂)
    (hsmall : e₁ < 2 ^ p.seedBits) :
    ∃ w : Protocol (Fin n),
      w.seedBits = p.seedBits + q.seedBits ∧ w.communication = q.communication ∧
      (∀ x, w.errorCount f x ≤ 2 ^ p.seedBits * e₂ + 2 ^ q.seedBits * e₁) ∧
      (∀ x y, f x = false → f y = false → w.distanceCount x y ≤ 2 ^ q.seedBits * d₁) ∧
      (∀ x y, f x = true → f y = true →
        w.distanceCount x y ≤ 2 * (2 ^ p.seedBits * d₂ + 2 ^ q.seedBits * e₁)) := by
  classical
  let wire := wires p
  let m (i : Fin n) (j : Fin (p.messageBits i)) := q.messageBits (wire ⟨i, j⟩)
  let curry := Equiv.piCurry (fun i j => Bits (m i j))
  let reorder := Equiv.piCongrLeft (fun j => Bits (q.messageBits j)) wire
  let group := (reorder.symm.trans curry).trans (Equiv.piCongrRight fun i => pack (m i))
  let seed : Bits (p.seedBits + q.seedBits) ≃ Bits p.seedBits × Bits q.seedBits :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, pow_add])
  let w : Protocol (Fin n) := {
    seedBits := p.seedBits + q.seedBits
    messageBits := fun i => ∑ j, m i j
    encode := fun i xi r => pack (m i) (fun j => q.encode (wire ⟨i, j⟩)
      (p.encode i xi (seed r).1 j) (seed r).2)
    decode := fun t => !(q.decode (group.symm t)) }
  let middle (x : Bits n) (r : Bits p.seedBits) := p.transcript x r
  let runSecond (t : (i : Fin n) → Bits (p.messageBits i)) := q.transcript (virtual p t)
  let raw (x : Bits n) (r : Bits p.seedBits × Bits q.seedBits) := runSecond (middle x r.1) r.2
  have htrans (x : Bits n) (r : Bits w.seedBits) : w.transcript x r = group (raw x (seed r)) := by
    funext i
    change pack (m i) (fun j => q.encode (wire ⟨i, j⟩)
      (p.encode i (x i) (seed r).1 j) (seed r).2) =
      pack (m i) (curry (reorder.symm (raw x (seed r))) i)
    apply congrArg (pack (m i))
    funext j
    simp only [curry, Equiv.trans_apply, Equiv.piCurry_apply, Sigma.curry,
      reorder, Equiv.piCongrLeft_symm_apply, raw, runSecond, Protocol.transcript, middle, virtual,
      Equiv.piCongrLeft_apply_apply, Equiv.piCurry_symm_apply, Sigma.uncurry, wire]
  have hComm : w.communication = q.communication := by
    change (∑ i, ∑ j, m i j) = ∑ j, q.messageBits j
    rw [← Fintype.sum_sigma (f := fun a => q.messageBits (wire a))]
    exact wire.sum_comp q.messageBits
  have hdist (x y : Bits n) : w.distanceCount x y ≤ lawDistance (raw x) (raw y) := by
    have hcount (x : Bits n) (t : (i : Fin n) → Bits (w.messageBits i)) :
        fiberCount (w.transcript x) t = fiberCount (group ∘ raw x) t :=
      fiberCount_eq_of_equiv _ _ seed (htrans x) t
    rw [← lawDistance_eq_protocol]
    unfold lawDistance
    simp_rw [hcount]
    exact lawDistance_map_le (raw x) (raw y) group
  let ok (x : Bits n) (r : Bits p.seedBits) := decide (p.decode (middle x r) = f x)
  have hbadCount (x : Bits n) : fiberCount (ok x) false = p.errorCount f x := by
    simp [ok, middle, Protocol.errorCount, fiberCount]
  have hinner (t : (i : Fin n) → Bits (p.messageBits i)) :
      fiberCount (fun s => decide (Bool.not (q.decode (runSecond t s)) ≠ p.decode t)) true ≤ e₂ := by
    have hsame : (fun s => decide (Bool.not (q.decode (runSecond t s)) ≠ p.decode t)) =
        fun s => decide (q.decode (q.transcript (virtual p t) s) ≠ secondTarget p (virtual p t)) := by
      funext s
      simp only [secondTarget, Equiv.symm_apply_apply, runSecond]
      cases p.decode t <;> cases q.decode (q.transcript (virtual p t) s) <;> rfl
    rw [hsame]
    exact he₂ _
  refine ⟨w, rfl, hComm, ?_, ?_, ?_⟩
  · intro x
    have he : w.errorCount f x = fiberCount
        (fun r : Bits p.seedBits × Bits q.seedBits => decide (Bool.not (q.decode (raw x r)) ≠ f x)) true := by
      apply fiberCount_eq_of_equiv _ _ seed
      intro r
      simp only [htrans, w, Equiv.symm_apply_apply]
    let sample (r : Bits p.seedBits) (s : Bits q.seedBits) := decide (Bool.not (q.decode (raw x (r, s))) ≠ f x)
    rw [he, fiberCount_kernel sample]
    have hg (r : Bits p.seedBits) (hr : ok x r = true) : fiberCount (sample r) true ≤ e₂ := by
      have hr' : p.decode (middle x r) = f x := of_decide_eq_true hr
      simpa [sample, raw, hr'] using hinner (middle x r)
    calc
      _ ≤ Fintype.card (Bits p.seedBits) * e₂ + Fintype.card (Bits q.seedBits) * fiberCount (ok x) false :=
        sum_bound_on_good (ok x) _ e₂ _ hg (fun r => fiberCount_le_card (sample r) true)
      _ ≤ _ := by
        rw [card_bits, card_bits, hbadCount]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (he₁ x)) _
  · intro x y hx hy
    let joint (v : Bits n) (r : Bits p.seedBits × Bits q.seedBits) := (middle v r.1, r.2)
    have h := lawDistance_map_le (joint x) (joint y) (fun z => runSecond z.1 z.2)
    change lawDistance (raw x) (raw y) ≤ lawDistance (joint x) (joint y) at h
    change lawDistance (raw x) (raw y) ≤
      lawDistance (fun r : Bits p.seedBits × Bits q.seedBits => (p.transcript x r.1, r.2))
        (fun r => (p.transcript y r.1, r.2)) at h
    rw [lawDistance_addSeed, lawDistance_eq_protocol, card_bits] at h
    exact (hdist x y).trans (h.trans (Nat.mul_le_mul_left _ (hd₁ x y hx hy)))
  · intro x y hx hy
    have hex : ∃ r, ok x r = true := by
      by_contra h
      have hall (r : Bits p.seedBits) : ok x r = false := by
        cases hr : ok x r with
        | true => exact (h ⟨r, hr⟩).elim
        | false => rfl
      have hz : fiberCount (ok x) false = 2 ^ p.seedBits := by simp [fiberCount, hall]
      have hb := he₁ x
      rw [← hbadCount, hz] at hb
      omega
    obtain ⟨r₀, hr₀⟩ := hex
    let t₀ := middle x r₀
    have ht₀ : p.decode t₀ = true := (of_decide_eq_true hr₀ : p.decode t₀ = f x).trans hx
    let anchor (r : Bits p.seedBits × Bits q.seedBits) := runSecond t₀ r.2
    have hb (z : Bits n) (hz : f z = true) : lawDistance (raw z) anchor ≤
        2 ^ p.seedBits * d₂ + 2 ^ q.seedBits * e₁ := by
      have hg (r : Bits p.seedBits) (hr : ok z r = true) : lawDistance (runSecond (middle z r))
          (runSecond t₀) ≤ d₂ := by
        have hr' := (of_decide_eq_true hr : p.decode (middle z r) = f z).trans hz
        change lawDistance (q.transcript (virtual p (middle z r))) (q.transcript (virtual p t₀)) ≤ _
        rw [lawDistance_eq_protocol]
        apply hd₂ <;> simp [secondTarget, hr', ht₀]
      calc
        _ ≤ Fintype.card (Bits p.seedBits) * d₂ + Fintype.card (Bits q.seedBits) * fiberCount (ok z) false :=
          lawDistance_kernel_bound (fun r => runSecond (middle z r)) (runSecond t₀) (ok z) d₂ hg
        _ ≤ _ := by
          rw [card_bits, card_bits, hbadCount]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (he₁ z)) _
    refine (hdist x y).trans ((lawDistance_triangle _ anchor _).trans ?_)
    rw [lawDistance_comm anchor (raw y), two_mul]
    exact Nat.add_le_add (hb x hx) (hb y hy)

end Composition

open _root_.PolynomialPSM.Composition in
/-- One-sided approximate PSM at arbitrary precision and the exact compiler imply the
uniform polynomial bound. The two protocol calls use independent fair tapes. -/
theorem composeAt {C degree : ℕ} (h : OneSidedAt C degree) (compile : HasPerfectCompiler) :
    PerfectAt (composedCoefficient C degree) (composedDegree degree) := by
  let firstCoefficient := C * 9 ^ degree
  let secondDegree := (degree + 1) * degree
  let secondCoefficient := C * (firstCoefficient + 9) ^ degree
  let combinedDegree := degree + secondDegree + 1
  let combinedCoefficient := firstCoefficient + 2 * secondCoefficient + 1
  intro n f
  let precision := 4 * n + 8
  let A : ℕ := 2 ^ precision
  let P : ℕ := 2 ^ (4 * n + 6)
  have hA : A = P * 4 := by
    dsimp [A, P, precision]
    rw [show 4 * n + 8 = (4 * n + 6) + 2 by omega, pow_add]
    rfl
  have hApos : 0 < A := Nat.pow_pos (by decide)
  have hAgt : 1 < A := by
    have hP : 0 < P := Nat.pow_pos (by decide)
    omega
  obtain ⟨p, hpError, hpPrivacy, hpComm, hpSeed⟩ := h n precision f
  obtain ⟨q, hqError, hqPrivacy, hqComm, hqSeed⟩ := h p.communication precision (secondTarget p)
  let S₁ : ℕ := 2 ^ p.seedBits
  let S₂ : ℕ := 2 ^ q.seedBits
  let B₁ := S₁ / A
  let B₂ := S₂ / A
  have hdiv (k s : ℕ) (hk : A * k ≤ s) : k ≤ s / A :=
    (Nat.le_div_iff_mul_le hApos).mpr (by rwa [Nat.mul_comm])
  have hsmall : B₁ < S₁ := Nat.div_lt_self (Nat.pow_pos (by decide)) hAgt
  obtain ⟨w, hwSeed, hwComm, hwError, hwZeros, hwOnes⟩ := approximateComposition p q f B₁ B₁ B₂ B₂
    (fun x => hdiv _ _ (hpError x)) (fun x y hx hy => hdiv _ _ (hpPrivacy x y hx hy))
    (fun x => hdiv _ _ (hqError x)) (fun x y hx hy => hdiv _ _ (hqPrivacy x y hx hy)) hsmall
  have hPair : A * (S₁ * B₂ + S₂ * B₁) ≤ 2 * (S₁ * S₂) := by
    calc
      _ = S₁ * (A * B₂) + S₂ * (A * B₁) := by ring
      _ ≤ S₁ * S₂ + S₂ * S₁ := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_div_le ..)) (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
      _ = _ := by ring
  have hLarger : A * (2 * (S₁ * B₂ + S₂ * B₁)) ≤ 4 * (S₁ * S₂) := by
    calc
      _ = 2 * (A * (S₁ * B₂ + S₂ * B₁)) := by ring
      _ ≤ 2 * (2 * (S₁ * S₂)) := Nat.mul_le_mul_left _ hPair
      _ = _ := by ring
  have hScaled (k : ℕ) (hk : k ≤ 2 * (S₁ * B₂ + S₂ * B₁)) : P * k ≤ 2 ^ w.seedBits := by
    have hk' := (Nat.mul_le_mul_left A hk).trans hLarger
    rw [hA, show P * 4 * k = 4 * (P * k) by ring] at hk'
    rw [hwSeed, pow_add]
    change P * k ≤ S₁ * S₂
    omega
  have he (x : Bits n) : P * w.errorCount f x ≤ 2 ^ w.seedBits := by
    apply hScaled
    exact (hwError x).trans (by change S₁ * B₂ + S₂ * B₁ ≤ _; omega)
  have hd (x y : Bits n) (hxy : f x = f y) : P * w.distanceCount x y ≤ 2 ^ w.seedBits := by
    apply hScaled
    cases hx : f x with
    | false =>
      exact (hwZeros x y hx (hxy.symm.trans hx)).trans (by change S₂ * B₁ ≤ _; omega)
    | true => exact hwOnes x y hx (hxy.symm.trans hx)
  obtain ⟨perfect, hCorrect, hPrivate, hComm, hSeed⟩ := compile n f w he hd
  let base := n + 1
  have hbase : 0 < base := by dsimp [base]; omega
  have hFirst (r : ℕ) (hr : r ≤ C * (n + precision + 1) ^ degree) :
      r ≤ firstCoefficient * base ^ degree := by
    have harg : n + precision + 1 ≤ 9 * base := by dsimp [base, precision]; omega
    calc
      _ ≤ C * (n + precision + 1) ^ degree := hr
      _ ≤ C * (9 * base) ^ degree := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = _ := by simp [firstCoefficient, mul_pow, Nat.mul_assoc]
  have hSecond (r : ℕ) (hr : r ≤ C * (p.communication + precision + 1) ^ degree) :
      r ≤ secondCoefficient * base ^ secondDegree := by
    have hp := hFirst _ hpComm
    have hPrecision : precision + 1 ≤ 9 * base := by dsimp [base, precision]; omega
    have hpow₁ : base ≤ base ^ (degree + 1) := by
      simpa using Nat.pow_le_pow_right hbase (show 1 ≤ degree + 1 by omega)
    have hpow₂ : base ^ degree ≤ base ^ (degree + 1) := Nat.pow_le_pow_right hbase (by omega)
    have harg : p.communication + precision + 1 ≤ (firstCoefficient + 9) * base ^ (degree + 1) := by
      rw [Nat.add_mul, Nat.add_assoc]
      exact Nat.add_le_add (hp.trans (Nat.mul_le_mul_left _ hpow₂))
        (hPrecision.trans (Nat.mul_le_mul_left _ hpow₁))
    calc
      _ ≤ C * (p.communication + precision + 1) ^ degree := hr
      _ ≤ C * ((firstCoefficient + 9) * base ^ (degree + 1)) ^ degree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = _ := by simp [secondCoefficient, secondDegree, mul_pow, pow_mul, Nat.mul_assoc]
  have hsum : w.communication + w.seedBits + 1 ≤ combinedCoefficient * base ^ combinedDegree := by
    have hpow₁ : base ^ degree ≤ base ^ combinedDegree :=
      Nat.pow_le_pow_right hbase (by dsimp [combinedDegree]; omega)
    have hpow₂ : base ^ secondDegree ≤ base ^ combinedDegree :=
      Nat.pow_le_pow_right hbase (by dsimp [combinedDegree]; omega)
    have hcm := (hSecond _ hqComm).trans (Nat.mul_le_mul_left _ hpow₂)
    have hs₁ := (hFirst _ hpSeed).trans (Nat.mul_le_mul_left _ hpow₁)
    have hs₂ := (hSecond _ hqSeed).trans (Nat.mul_le_mul_left _ hpow₂)
    have hp : 1 ≤ base ^ combinedDegree := Nat.pow_pos hbase
    rw [hwComm, hwSeed]
    calc
      _ ≤ secondCoefficient * base ^ combinedDegree +
          (firstCoefficient * base ^ combinedDegree + secondCoefficient * base ^ combinedDegree) +
          base ^ combinedDegree := Nat.add_le_add (Nat.add_le_add hcm (Nat.add_le_add hs₁ hs₂)) hp
      _ = _ := by dsimp [combinedCoefficient]; ring
  have hfinal : 4 * (n + 1) ^ 4 * (w.communication + w.seedBits + 1) ≤
      4 * combinedCoefficient * (n + 1) ^ (combinedDegree + 4) := by
    calc
      _ ≤ 4 * base ^ 4 * (combinedCoefficient * base ^ combinedDegree) := Nat.mul_le_mul_left _ hsum
      _ = _ := by
        conv => rhs; rw [pow_add]
        change _ = 4 * combinedCoefficient * (base ^ combinedDegree * base ^ 4)
        ring
  exact ⟨perfect, hCorrect, hPrivate, hComm.trans hfinal, hSeed.trans hfinal⟩

end PolynomialPSM
end

section
open scoped BigOperators
open Finset PolynomialPSM.BooleanCube

namespace PolynomialPSM.OddSampler

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def parity (x : Cube ι) : Bit := ∑ i, x i

abbrev OddCube (ι : Type) [Fintype ι] := {x : Cube ι // parity x = 1}

abbrev Changed (a : Cube ι) (j : ι) := {z : OddCube ι // z.val j ≠ a j}

private theorem parity_split (i : ι) (x : Cube ι) :
    parity x = x i + ∑ j : {j // j ≠ i}, x j := by
  unfold parity
  rw [← sum_erase_add (s := (univ : Finset ι)) (f := x) (mem_univ i),
    Finset.sum_subtype (p := fun j => j ≠ i) (univ.erase i) (by simp) x, add_comm]

/-- In an odd string, deleting one coordinate is lossless because its parity determines it. -/
private noncomputable def omitParityBit (i : ι) : OddCube ι ≃ Cube {j // j ≠ i} := by
  let e := Equiv.funSplitAt i Bit
  have he (p : Bit × Cube {j // j ≠ i}) : parity (e.symm p) = p.1 + ∑ j, p.2 j := by
    rw [parity_split i]
    change (e (e.symm p)).1 + (∑ j, (e (e.symm p)).2 j) = _
    rw [Equiv.apply_symm_apply]
  exact {
    toFun := fun x => (e x.val).2
    invFun := fun w => ⟨e.symm (1 - ∑ j, w j, w), by rw [he, sub_add_cancel]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · have hx := x.property
        rw [parity_split i] at hx
        exact (eq_sub_of_add_eq hx).symm
      · rfl
    right_inv := fun w => congrArg Prod.snd (Equiv.apply_symm_apply e (1 - ∑ j, w j, w)) }

private theorem card_complement_singleton {α : Type} [Fintype α] [DecidableEq α] (i : α) :
    Fintype.card {j // j ≠ i} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]

theorem card_changed (hk : 2 ≤ Fintype.card ι) (a : Cube ι) (j : ι) :
    Fintype.card (Changed a j) = 2 ^ (Fintype.card ι - 2) := by
  classical
  obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) j
  let j' : {p // p ≠ i} := ⟨j, hij.symm⟩
  let e : Changed a j ≃ {w : Cube {p // p ≠ i} // w j' ≠ a j} :=
    (omitParityBit i).subtypeEquiv (fun _ => Iff.rfl)
  let split := Equiv.funSplitAt j' Bit
  let e' : {w : Cube {p // p ≠ i} // w j' ≠ a j} ≃
      ({b : Bit // b ≠ a j} × Cube {p : {q // q ≠ i} // p ≠ j'}) :=
    (split.subtypeEquiv (q := fun s => s.1 ≠ a j) (fun _ => Iff.rfl)).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun b : Bit => b ≠ a j))
  rw [Fintype.card_congr (e.trans e'), Fintype.card_prod, card_complement_singleton, ZMod.card,
    show 2 - 1 = 1 by decide, one_mul, Fintype.card_fun, ZMod.card, card_complement_singleton,
    card_complement_singleton]
  congr 1

/-- A uniform fair-bit sampler for odd strings with the specified coordinate flipped. -/
noncomputable def drawChanged (hk : 2 ≤ Fintype.card ι) (a : Cube ι) (j : ι) :
    Bits (Fintype.card ι - 2) ≃ Changed a j := Fintype.equivOfCardEq (by
  rw [card_changed hk]; simp [Bits])

noncomputable def distance (a z : Cube ι) : ℕ := (univ.filter fun j => z j ≠ a j).card

noncomputable def answersSampler (hk : 2 ≤ Fintype.card ι) (a : Cube ι) :
    (ι × Bits (Fintype.card ι - 2)) → OddCube ι :=
  fun r => (drawChanged hk a r.1 r.2).val

private theorem count_drawChanged (hk : 2 ≤ Fintype.card ι) (a : Cube ι) (j : ι) (z : OddCube ι) :
    fiberCount (fun r => (drawChanged hk a j r).val) z = if z.val j ≠ a j then 1 else 0 := by
  classical
  let e := drawChanged hk a j
  by_cases hz : z.val j ≠ a j
  · rw [if_pos hz]
    let r₀ := e.symm ⟨z, hz⟩
    have he (r : Bits (Fintype.card ι - 2)) : (e r).val = z ↔ r = r₀ := by
      change (e r).val = (⟨z, hz⟩ : Changed a j).val ↔ _
      rw [Subtype.val_inj, Equiv.eq_symm_apply]
    unfold fiberCount
    convert card_singleton r₀ using 1
    congr 1
    ext r
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using he r
  · rw [if_neg hz]
    exact (fiberCount_eq_zero_iff _ _).mpr (fun r he => hz (he ▸ (e r).property))

/-- This sampler needs only the designated answer bit. -/
noncomputable def drawBit (hk : 2 ≤ Fintype.card ι) (j : ι) (b : Bit)
    (r : Bits (Fintype.card ι - 2)) : OddCube ι := (drawChanged hk (fun _ => b) j r).val

theorem drawBit_count (hk : 2 ≤ Fintype.card ι) (a : Cube ι) (z : OddCube ι) :
    fiberCount (fun r : ι × Bits (Fintype.card ι - 2) => drawBit hk r.1 (a r.1) r.2) z = distance a z.val := by
  classical
  rw [Composition.fiberCount_kernel (fun j r => drawBit hk j (a j) r)]
  simp_rw [drawBit, count_drawChanged, ← sum_filter, sum_const, nsmul_one, Nat.cast_id]
  rfl

/-- Each odd string has a number of preimages equal to its distance from the answer vector. -/
theorem answersSampler_count (hk : 2 ≤ Fintype.card ι) (a : Cube ι) (z : OddCube ι) :
    fiberCount (answersSampler hk a) z = distance a z.val := by
  classical
  unfold answersSampler
  rw [Composition.fiberCount_kernel (fun j r => (drawChanged hk a j r).val)]
  simp_rw [count_drawChanged, ← sum_filter, sum_const, nsmul_one, Nat.cast_id]
  rfl

noncomputable def mass (a : Cube ι) (z : OddCube ι) : ℝ :=
  (distance a z.val : ℝ) / ((Fintype.card ι : ℝ) * 2 ^ (Fintype.card ι - 2))

omit [DecidableEq ι] in
theorem mass_nonneg (a : Cube ι) (z : OddCube ι) : 0 ≤ mass a z := by unfold mass; positivity

theorem sum_mass (hk : 2 ≤ Fintype.card ι) (a : Cube ι) : ∑ z, mass a z = 1 := by
  classical
  have hCount := sum_fiberCount (answersSampler hk a)
  simp_rw [answersSampler_count, Fintype.card_prod] at hCount
  have hSize : Fintype.card (Bits (Fintype.card ι - 2)) = 2 ^ (Fintype.card ι - 2) := by simp [Bits]
  rw [hSize] at hCount
  unfold mass
  simp_rw [div_eq_mul_inv, ← sum_mul]
  rw [← Nat.cast_sum, hCount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv, div_self]
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  positivity

private noncomputable def supportEquiv : Cube ι ≃ Finset ι := by
  classical
  refine ⟨fun x => univ.filter (fun i => x i = 1), fun s i => if i ∈ s then 1 else 0, ?_, ?_⟩
  · intro x
    funext i
    rcases bit_cases (x i) with h | h <;> simp [h]
  · intro s
    ext i
    by_cases h : i ∈ s <;> simp [h]

private theorem parity_support (x : Cube ι) : parity x = ((supportEquiv x).card : Bit) := by
  classical
  have h (i : ι) : x i = if x i = 1 then 1 else 0 := by
    rcases bit_cases (x i) with h | h <;> simp [h]
  unfold parity
  rw [sum_congr rfl (fun i _ => h i), ← sum_filter, sum_const, nsmul_one]
  rfl

private theorem distance_support (a x : Cube ι) : distance a x = (supportEquiv (x + a)).card := by
  classical
  unfold distance supportEquiv
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (a i) with ha | ha <;>
    simp [hx, ha, ZModModule.add_self]

omit [DecidableEq ι] in
private theorem sum_by_size (f : ℕ → ℝ) :
    (∑ s : Finset ι, f s.card) = ∑ d ∈ range (Fintype.card ι + 1), (Fintype.card ι).choose d * f d := by
  classical
  have hMap (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) : s.card ∈ range (Fintype.card ι + 1) :=
    mem_range.mpr ((card_le_univ s).trans_lt (Nat.lt_succ_self _))
  rw [← sum_fiberwise_of_maps_to hMap (fun s => f s.card)]
  apply sum_congr rfl
  intro d _
  have hS : ((univ : Finset (Finset ι)).filter fun s => s.card = d) = (univ : Finset ι).powersetCard d := by
    ext s
    simp [mem_powersetCard]
  calc
    _ = ∑ s ∈ ((univ : Finset (Finset ι)).filter fun s => s.card = d), f d :=
      sum_congr rfl (fun s hs => congrArg f (mem_filter.mp hs).2)
    _ = _ := by rw [hS, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]

/-- The entropy of a distance-weighted odd string depends only on the parity of the
answer vector. The two sums are exactly the quantities in `EntropyGap`. -/
theorem entropy_mass (a : Cube ι) :
    (∑ z : OddCube ι, -(mass a z * Real.log (mass a z)) / Real.log 2) =
      distanceEntropy (Fintype.card ι) (decide (parity a = 0)) := by
  classical
  let k := Fintype.card ι
  let term (d : ℕ) : ℝ := by
    let p : ℝ := (d : ℝ) / ((k : ℝ) * 2 ^ (k - 2))
    exact -(p * Real.log p) / Real.log 2
  let good (d : ℕ) : Prop := (d % 2 = 1 ↔ decide (parity a = 0) = true)
  let g (d : ℕ) := if good d then term d else 0
  let e : Cube ι ≃ Finset ι := (Equiv.addRight a).trans supportEquiv
  have he (x : Cube ι) : (e x).card = distance a x := (distance_support a x).symm
  have hp (x : Cube ι) : parity x = 1 ↔ good (e x).card := by
    have hv : ((e x).card : Bit) = parity x + parity a := by
      change ((supportEquiv (x + a)).card : Bit) = _
      rw [← parity_support]
      simp [parity, Pi.add_apply, sum_add_distrib]
    rcases bit_cases (parity a) with ha | ha
    · rw [ha, add_zero] at hv
      have hOne : ((e x).card : Bit) = 1 ↔ (e x).card % 2 = 1 := by
        simpa using ZMod.natCast_eq_natCast_iff' (e x).card 1 2
      simpa [good, ha, ← hv] using hOne
    · rw [ha] at hv
      have hz : ((e x).card : Bit) = 0 ↔ (e x).card % 2 = 0 := by
        simpa using ZMod.natCast_eq_natCast_iff' (e x).card 0 2
      have hOne : parity x = 1 ↔ ((e x).card : Bit) = 0 := by
        rw [hv]
        rcases bit_cases (parity x) with hx | hx <;> simp [hx, ZModModule.add_self]
      exact hOne.trans (hz.trans (by simp [good, ha]))
  have hs : (∑ z : OddCube ι, term (distance a z.val)) = ∑ s : {s : Finset ι // good s.card}, term s.val.card :=
    Fintype.sum_equiv (e.subtypeEquiv hp) _ _ (fun z => congrArg term (he z.val).symm)
  change (∑ z : OddCube ι, term (distance a z.val)) = _
  rw [hs, ← Finset.sum_subtype (p := fun s : Finset ι => good s.card)
    (univ.filter (fun s : Finset ι => good s.card)) (by simp) (fun s => term s.card), sum_filter]
  change (∑ s : Finset ι, g s.card) = _
  rw [sum_by_size]
  have hRange : range (k + 1) = insert 0 (Icc 1 k) := by ext d; simp; omega
  change (∑ d ∈ range (k + 1), (k.choose d : ℝ) * g d) = _
  rw [hRange, sum_insert (by simp : 0 ∉ Icc 1 k)]
  simp only [g, term, Nat.cast_zero, zero_div, zero_mul, neg_zero, ite_self, mul_zero, zero_add]
  unfold distanceEntropy
  apply sum_congr rfl
  intro d _
  by_cases hd : good d <;> simp [good, k, hd]

end PolynomialPSM.OddSampler
end

section
open scoped BigOperators
open Finset

namespace PolynomialPSM.FiniteConcentration

variable {A : Type} [Fintype A]

noncomputable def productMass {r : ℕ} (w : Fin r → A → ℝ) (x : Fin r → A) : ℝ := ∏ i, w i (x i)

omit [Fintype A] in
theorem productMass_nonneg {r : ℕ} (w : Fin r → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (x : Fin r → A) :
    0 ≤ productMass w x := prod_nonneg (fun i _ => hw i (x i))

theorem sum_productMass {r : ℕ} (w : Fin r → A → ℝ) (h : ∀ i, ∑ a, w i a = 1) :
    (∑ x : Fin r → A, productMass w x) = 1 := by
  unfold productMass
  rw [← Fintype.prod_sum w]
  simp [h]

private theorem exp_le_quadratic {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  linarith [le_abs_self (Real.exp x - 1 - x), Real.abs_exp_sub_one_sub_id_le hx]

private theorem one_step (w g : A → ℝ) (B a : ℝ) (hn : ∀ x, 0 ≤ w x) (hmass : ∑ x, w x = 1)
    (hmean : ∑ x, w x * g x = 0) (hg : ∀ x, |g x| ≤ B) (ha : 0 ≤ a) (hab : a * B ≤ 1) :
    (∑ x, w x * Real.exp (a * g x)) ≤ Real.exp ((a * B) ^ 2) := by
  have hAbs (x : A) : |a * g x| ≤ a * B := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hg x) ha
  have hPoint (x : A) : Real.exp (a * g x) ≤ 1 + a * g x + (a * B) ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg (a * g x)) (hAbs x) 2
    rw [sq_abs] at hsq
    exact (exp_le_quadratic ((hAbs x).trans hab)).trans (add_le_add_right hsq _)
  have hLinear : (∑ x, w x * (a * g x)) = 0 := by
    rw [← mul_zero a, ← hmean, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  calc
    _ ≤ ∑ x, w x * (1 + a * g x + (a * B) ^ 2) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hPoint x) (hn x))
    _ = 1 + (a * B) ^ 2 := by
      simp only [mul_add, mul_one, sum_add_distrib, hmass, hLinear, add_zero, ← sum_mul, one_mul]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp ((a * B) ^ 2)

/-- Exponential concentration for bounded independent samples on a finite space.
The upper-tail event is expressed directly as a sum of its product masses. -/
theorem upper_tail {r : ℕ} (w g : Fin r → A → ℝ) (B δ : ℝ)
    (hn : ∀ i x, 0 ≤ w i x) (hmass : ∀ i, ∑ x, w i x = 1) (hmean : ∀ i, ∑ x, w i x * g i x = 0)
    (hg : ∀ i x, |g i x| ≤ B) (hB : 0 < B) (hδ : 0 < δ) (hδB : δ ≤ B) : by
    classical
    exact (∑ x ∈ (univ : Finset (Fin r → A)).filter (fun x => r * δ ≤ ∑ i, g i (x i)),
          productMass w x) ≤ Real.exp (-(r : ℝ) * δ ^ 2 / (4 * B ^ 2)) := by
  classical
  let a := δ / (2 * B ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a * B ≤ 1 := by
    calc
      _ ≤ B / (2 * B ^ 2) * B := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδB (by positivity)) hB.le
      _ = 1 / 2 := by field_simp [hB.ne']
      _ ≤ 1 := by norm_num
  let U := (univ : Finset (Fin r → A)).filter (fun x => r * δ ≤ ∑ i, g i (x i))
  let moment (i : Fin r) := ∑ x, w i x * Real.exp (a * g i x)
  have hm (i : Fin r) : 0 ≤ moment i := sum_nonneg (fun x _ => mul_nonneg (hn i x) (Real.exp_nonneg _))
  have hReal (x : Fin r → A) :
      productMass w x * Real.exp (a * (∑ i, g i (x i)) - a * r * δ) =
        Real.exp (-(a * r * δ)) * ∏ i, w i (x i) * Real.exp (a * g i (x i)) := by
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sub_eq_add_neg, Real.exp_add]
    unfold productMass
    ring
  change (∑ x ∈ U, productMass w x) ≤ _
  calc
    _ ≤ ∑ x ∈ U, productMass w x * Real.exp (a * (∑ i, g i (x i)) - a * r * δ) := by
      apply sum_le_sum
      intro x hx
      have hx' := (mem_filter.mp hx).2
      have he : 1 ≤ Real.exp (a * (∑ i, g i (x i)) - a * r * δ) := by
        apply Real.one_le_exp_iff.mpr
        rw [sub_nonneg, mul_assoc]
        exact mul_le_mul_of_nonneg_left hx' ha.le
      exact le_mul_of_one_le_right (productMass_nonneg w hn x) he
    _ ≤ ∑ x, productMass w x * Real.exp (a * (∑ i, g i (x i)) - a * r * δ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
        mul_nonneg (productMass_nonneg w hn x) (Real.exp_nonneg _))
    _ = Real.exp (-(a * r * δ)) * ∏ i, moment i := by
      simp_rw [hReal, ← mul_sum]
      rw [← Fintype.prod_sum (fun i : Fin r => fun x => w i x * Real.exp (a * g i x))]
    _ ≤ Real.exp (-(a * r * δ)) * (Real.exp ((a * B) ^ 2)) ^ r :=
      mul_le_mul_of_nonneg_left (by
        rw [← show (∏ _i : Fin r, Real.exp ((a * B) ^ 2)) = (Real.exp ((a * B) ^ 2)) ^ r by simp]
        exact Finset.prod_le_prod (fun i _ => hm i) (fun i _ =>
          one_step (w i) (g i) B a (hn i) (hmass i) (hmean i) (hg i) ha.le hab)) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [a]
      field_simp [hB.ne']; ring

end PolynomialPSM.FiniteConcentration
end

section
open scoped BigOperators
open Finset PolynomialPSM.BooleanCube

namespace PolynomialPSM.TapeSampler

abbrev Tape (n r : ℕ) := Fin r → QuadraticTable n

structure Answers (n r : ℕ) where
  shifted : Fin r → Tape n r → Bit
  last : Tape n r → Bit

def Answers.padded {n r : ℕ} (A : Answers n r) (j : ℕ) (u : Tape n r) : Bit :=
  if hj : j < r then A.shifted ⟨j, hj⟩ u else if j = r then A.last u else 0

private theorem shiftBlock_involutive {n r : ℕ} (x : Bits n) (j : Fin r) :
    Function.Involutive (shiftBlock x j) := by
  intro u
  funext i
  by_cases hi : i = j <;> simp [shiftBlock, hi, add_assoc, ZModModule.add_self]

def move {n r : ℕ} (x : Bits n) (j : ℕ) : Tape n r ≃ Tape n r :=
  if h : j < r then
    ⟨shiftBlock x ⟨j, h⟩, shiftBlock x ⟨j, h⟩,
      shiftBlock_involutive x _, shiftBlock_involutive x _⟩
  else Equiv.refl _

theorem move_apply {n r : ℕ} (x : Bits n) (j : ℕ) (u : Tape n r) (i : Fin r) :
    move x j u i = if i.val = j then u i + monomialShift x else u i := by
  by_cases hj : j < r
  · rw [move, dif_pos hj]
    change shiftBlock x ⟨j, hj⟩ u i = _
    simp [shiftBlock, Fin.ext_iff]
  · have hne : i.val ≠ j := fun e => hj (e ▸ i.isLt)
    simp [move, hj, hne]

def reconstructed {n r k : ℕ} (A : Answers n r) (x : Bits n) (t : Tape n r) : Cube (Fin k) :=
  fun j => A.padded j.val ((move x j.val).symm t)

theorem reconstructed_parity {n r k : ℕ} (A : Answers n r) (hkr : r < k) (f : Bits n → Bool)
    (h : ∀ x t, (∑ j, A.shifted j (shiftBlock x j t)) + A.last t = if f x then 1 else 0)
    (x : Bits n) (t : Tape n r) : OddSampler.parity (reconstructed (k := k) A x t) = if f x then 1 else 0 := by
  let F (j : ℕ) := A.padded j ((move x j).symm t)
  change (∑ j : Fin k, F j.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  rw [← sum_subset (range_mono (show r + 1 ≤ k from hkr)) (fun j hj hnot => ?_)]
  · rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    have hr : F r = A.last t := by simp [F, Answers.padded, move]
    have hlt (j : Fin r) : F j.val = A.shifted j (shiftBlock x j t) := by
      simp [F, Answers.padded, move, j.isLt]
      rfl
    simpa only [hlt, hr] using h x t
  · have hj' : r < j := by simp only [mem_range] at hnot; omega
    simp [F, Answers.padded, (Nat.not_lt_of_ge hj'.le), hj'.ne']

abbrev ServerSeed (k : ℕ) := Fin k × Bits (Fintype.card (Fin k) - 2)

abbrev Seed (n r k : ℕ) := Tape n r × ServerSeed k

noncomputable def emitted {n r k : ℕ} (hk : 2 ≤ k) (A : Answers n r) (u : Seed n r k) : OddSampler.OddCube (Fin k) :=
  OddSampler.drawBit (by simpa using hk) u.2.1 (A.padded u.2.1.val u.1) u.2.2

noncomputable def sample {n r k : ℕ} (hk : 2 ≤ k) (A : Answers n r) (x : Bits n) (u : Seed n r k) :
    Tape n r × OddSampler.OddCube (Fin k) := (move x u.2.1.val u.1, emitted hk A u)

theorem count_keep_first {α β τ : Type} [Fintype α] [Fintype β]
    (f : α → β → τ) (t : α) (z : τ) :
    fiberCount (fun u : α × β => (u.1, f u.1 u.2)) (t, z) = fiberCount (f t) z := by
  classical
  rw [Composition.fiberCount_kernel (fun a b => (a, f a b))]
  have h (a : α) : fiberCount (fun b => (a, f a b)) (t, z) = if a = t then fiberCount (f t) z else 0 := by
    by_cases ha : a = t
    · subst a
      simp only [fiberCount]
      congr 1
      ext u
      simp
    · rw [if_neg ha]
      exact (fiberCount_eq_zero_iff _ _).mpr (fun b e => ha (congrArg Prod.fst e))
  simp [h]

/-- Conditioning on the released tape gives one uniform choice of the server slot
and one uniform odd string with that slot flipped. The seed count is the distance. -/
theorem sample_count {n r k : ℕ} (hk : 2 ≤ k) (A : Answers n r) (x : Bits n)
    (t : Tape n r) (z : OddSampler.OddCube (Fin k)) :
    fiberCount (sample hk A x) (t, z) = OddSampler.distance (reconstructed A x t) z.val := by
  let e : Seed n r k ≃ Seed n r k := Equiv.prodCongrLeft (fun u : ServerSeed k => move x u.1.val)
  let f (t' : Tape n r) (u : ServerSeed k) :=
    OddSampler.drawBit (by simpa using hk) u.1 (reconstructed A x t' u.1) u.2
  have h (u : Seed n r k) : sample hk A x u = ((e u).1, f (e u).1 (e u).2) := by
    simp [sample, emitted, e, f, reconstructed]
  rw [fiberCount_eq_of_equiv _ (fun u => (u.1, f u.1 u.2)) e h, count_keep_first]
  exact OddSampler.drawBit_count (by simpa) (reconstructed A x t) z

theorem count_pi {α β : Type} [Fintype α] (d : ℕ) (s : Fin d → α → β) (t : Fin d → β) :
    fiberCount (fun r : Fin d → α => fun i => s i (r i)) t = ∏ i, fiberCount (s i) (t i) := by
  classical
  let e : {r : Fin d → α // (fun i => s i (r i)) = t} ≃ ((i : Fin d) → {a // s i a = t i}) := {
    toFun := fun r i => ⟨r.val i, congrFun r.property i⟩
    invFun := fun f => ⟨fun i => (f i).val, funext fun i => (f i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  simpa only [Fintype.card_pi, Fintype.card_subtype, fiberCount] using h

end PolynomialPSM.TapeSampler
end

section
open scoped BigOperators
open Finset PolynomialPSM.BooleanCube

namespace PolynomialPSM.FiniteHashing

section Bounds

variable {X H Y : Type} [Fintype X] [Fintype H] [Fintype Y] [DecidableEq Y]

noncomputable def binMass (hash : H → X → Y) (w : X → ℝ) (h : H) (y : Y) : ℝ :=
  ∑ x, if hash h x = y then w x else 0

omit [Fintype H] in
theorem sum_binMass (hash : H → X → Y) (w : X → ℝ) (h : H) :
    ∑ y, binMass hash w h y = ∑ x, w x := by
  unfold binMass
  rw [sum_comm]
  simp

/-- The collision probability of two distinct inputs is the inverse output alphabet size. -/
def UniformCollisions (hash : H → X → Y) : Prop :=
  ∀ x x', x ≠ x' → (∑ h, if hash h x = hash h x' then (1 : ℝ) else 0) =
    (Fintype.card H : ℝ) / Fintype.card Y

omit [Fintype H] in
private theorem mass_square (hash : H → X → Y) (w : X → ℝ) (h : H) :
    (∑ y, (binMass hash w h y) ^ 2) =
      ∑ x, ∑ x', if hash h x = hash h x' then w x * w x' else 0 := by
  have hExpand (y : Y) : (binMass hash w h y) ^ 2 =
      ∑ x, ∑ x', if hash h x = y then (if hash h x' = y then w x * w x' else 0) else 0 := by
    rw [binMass, pow_two, Finset.sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro x' _
    by_cases hx : hash h x = y <;> by_cases hy : hash h x' = y <;> simp [hx, hy]
  simp_rw [hExpand]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro x' _
  simp [eq_comm]

private theorem total_mass_square (hash : H → X → Y) (w : X → ℝ) (hc : UniformCollisions hash) :
    (∑ h, ∑ y, (binMass hash w h y) ^ 2) =
      ((Fintype.card H : ℝ) - (Fintype.card H : ℝ) / Fintype.card Y) * (∑ x, (w x) ^ 2) +
      ((Fintype.card H : ℝ) / Fintype.card Y) * (∑ x, w x) ^ 2 := by
  classical
  let b := (Fintype.card H : ℝ) / Fintype.card Y
  let c := (Fintype.card H : ℝ) - b
  have hsum (x x' : X) : (∑ h, if hash h x = hash h x' then w x * w x' else 0) =
      (if x = x' then c * (w x) ^ 2 else 0) + b * (w x * w x') := by
    by_cases hx : x = x'
    · subst x'
      simp [sum_const, nsmul_eq_mul, b, c]
      ring
    · have h := hc x x' hx
      simp only [if_neg hx, zero_add]
      have he : (∑ h, (if hash h x = hash h x' then (1 : ℝ) else 0) * (w x * w x')) =
          b * (w x * w x') := by rw [← sum_mul, h]
      simpa only [ite_mul, one_mul, zero_mul] using he
  simp_rw [mass_square]
  rw [sum_comm]
  have hSwap (x : X) :
      (∑ h, ∑ x', if hash h x = hash h x' then w x * w x' else 0) =
        ∑ x', ∑ h, if hash h x = hash h x' then w x * w x' else 0 := sum_comm
  simp_rw [hSwap, hsum, sum_add_distrib]
  have hDiag (x : X) : (∑ x', if x = x' then c * (w x) ^ 2 else 0) = c * (w x) ^ 2 := by simp
  simp_rw [hDiag, ← mul_sum]
  rw [← sum_mul, pow_two]

private theorem squared_deviation [Nonempty Y] (hash : H → X → Y) (w : X → ℝ)
    (hc : UniformCollisions hash) :
    (∑ h, ∑ y, (binMass hash w h y - (∑ x, w x) / Fintype.card Y) ^ 2) ≤
      (Fintype.card H : ℝ) * ∑ x, (w x) ^ 2 := by
  let M := ∑ x, w x
  let K : ℝ := Fintype.card Y
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (Fintype.card_pos (α := Y))
  have hExpand (h : H) : (∑ y, (binMass hash w h y - M / K) ^ 2) =
      (∑ y, (binMass hash w h y) ^ 2) - M ^ 2 / K := by
    have ht (y : Y) : (binMass hash w h y - M / K) ^ 2 =
        (binMass hash w h y) ^ 2 - (2 * (M / K)) * binMass hash w h y + (M / K) ^ 2 := by ring
    simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_binMass, sum_const, card_univ, nsmul_eq_mul]
    change _ - 2 * (M / K) * M + K * (M / K) ^ 2 = _ - M ^ 2 / K
    field_simp [hK.ne']; ring
  change (∑ h, ∑ y, (binMass hash w h y - M / K) ^ 2) ≤ _
  simp_rw [hExpand, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [total_mass_square hash w hc]
  change ((Fintype.card H : ℝ) - (Fintype.card H : ℝ) / K) * (∑ x, (w x) ^ 2) +
    (Fintype.card H : ℝ) / K * M ^ 2 - (Fintype.card H : ℝ) * (M ^ 2 / K) ≤ _
  rw [div_mul_eq_mul_div, ← mul_div_assoc, add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

/-- A finite form of the strong leftover hash bound, stated for subprobability weights
and squared average L1 distance. This avoids a square-root rounding convention. -/
theorem leftover_bound [Nonempty H] [Nonempty Y] (hash : H → X → Y) (w : X → ℝ) (cap : ℝ)
    (hc : UniformCollisions hash) (hn : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ cap)
    (hcap : 0 ≤ cap) (hmass : ∑ x, w x ≤ 1) :
    ((∑ h, ∑ y, |binMass hash w h y - (∑ x, w x) / Fintype.card Y|) / Fintype.card H) ^ 2 ≤
      (Fintype.card Y : ℝ) * cap := by
  let M := ∑ x, w x
  let d (u : H × Y) := binMass hash w u.1 u.2 - M / Fintype.card Y
  let sizeH : ℝ := Fintype.card H
  let sizeY : ℝ := Fintype.card Y
  have hH : 0 < sizeH := by dsimp [sizeH]; exact_mod_cast (Fintype.card_pos (α := H))
  have hY : 0 < sizeY := by dsimp [sizeY]; exact_mod_cast (Fintype.card_pos (α := Y))
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (H × Y)) (fun u => |d u|) (fun _ => (1 : ℝ))
  have hCS' : (∑ u, |d u|) ^ 2 ≤ (sizeH * sizeY) * ∑ u, (d u) ^ 2 := by
    simpa only [mul_one, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, Nat.cast_mul, mul_comm (∑ u, (d u) ^ 2)] using hCS
  have hSq : (∑ x, (w x) ^ 2) ≤ cap := by
    calc
      _ ≤ ∑ x, cap * w x := sum_le_sum (fun x _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hw x) (hn x))
      _ = cap * M := by rw [mul_sum]
      _ ≤ cap := mul_le_of_le_one_right hcap hmass
  have hDev : (∑ u, (d u) ^ 2) ≤ sizeH * cap := by
    simp only [Fintype.sum_prod_type, d, M]
    exact (squared_deviation hash w hc).trans (mul_le_mul_of_nonneg_left hSq hH.le)
  have hTotal := hCS'.trans (mul_le_mul_of_nonneg_left hDev (mul_nonneg hH.le hY.le))
  change ((∑ h, ∑ y, |d (h, y)|) / sizeH) ^ 2 ≤ sizeY * cap
  rw [← Fintype.sum_prod_type (fun u : H × Y => |d u|), div_pow]
  apply (div_le_iff₀ (pow_pos hH 2)).2
  convert hTotal using 1; ring

end Bounds

section Binary

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev BinaryMatrix (I J : Type) := J → I → Bit

def binaryHash (a : BinaryMatrix I J) (x : Cube I) : Cube J :=
  fun j => ∑ i, a j i * x i

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem binaryHash_add (a b : BinaryMatrix I J) (x : Cube I) :
    binaryHash (a + b) x = binaryHash a x + binaryHash b x := by
  funext j
  simp only [binaryHash, Pi.add_apply, add_mul, sum_add_distrib]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem binaryHash_sub (a : BinaryMatrix I J) (x y : Cube I) :
    binaryHash a (x - y) = binaryHash a x - binaryHash a y := by
  funext j
  simp only [binaryHash, Pi.sub_apply, mul_sub, sum_sub_distrib]

private theorem binaryHash_fiber (x : Cube I) (hx : x ≠ 0) (y : Cube J) :
    fiberCount (fun a : BinaryMatrix I J => binaryHash a x) y =
      fiberCount (fun a : BinaryMatrix I J => binaryHash a x) 0 := by
  classical
  have hex : ∃ i, x i = 1 := by
    by_contra! h
    exact hx (funext (fun i => (bit_cases (x i)).resolve_right (h i)))
  obtain ⟨i, hi⟩ := hex
  let b : BinaryMatrix I J := fun j k => if k = i then -(y j) else 0
  have hb : binaryHash b x = -y := by
    funext j
    simp [binaryHash, b, ite_mul, hi]
  let e := Equiv.addRight b
  unfold fiberCount
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr (e.subtypeEquiv (fun a => ?_))
  simp only [mem_filter, mem_univ, true_and]
  change binaryHash a x = y ↔ binaryHash (a + b) x = 0
  rw [binaryHash_add, hb, ← sub_eq_add_neg, sub_eq_zero]

/-- A uniform binary matrix has exactly the required collision probability. -/
theorem binaryHash_uniform : UniformCollisions (binaryHash (I := I) (J := J)) := by
  classical
  intro x y hxy
  let f (a : BinaryMatrix I J) := binaryHash a (x - y)
  have hf (b : Cube J) : fiberCount f b = fiberCount f 0 :=
    binaryHash_fiber _ (sub_ne_zero.mpr hxy) _
  have hTotal : Fintype.card (BinaryMatrix I J) = Fintype.card (Cube J) * fiberCount f 0 := by
    rw [← sum_fiberCount f]
    simp [hf]
  have hCount : (∑ a : BinaryMatrix I J, if binaryHash a x = binaryHash a y then (1 : ℝ) else 0) =
      (fiberCount f 0 : ℝ) := by
    have he (a : BinaryMatrix I J) : binaryHash a x = binaryHash a y ↔ f a = 0 := by
      simp [f, binaryHash_sub, sub_eq_zero]
    simp_rw [he, ← sum_filter, sum_const, nsmul_one]
    have hs : (univ.filter (fun a => f a = 0)).card = fiberCount f 0 := by
      unfold fiberCount
      apply congrArg Finset.card
      ext a
      simp
    exact_mod_cast hs
  rw [hCount, eq_div_iff (by positivity : (Fintype.card (Cube J) : ℝ) ≠ 0)]
  exact_mod_cast (Nat.mul_comm _ _).trans hTotal.symm

end Binary
end PolynomialPSM.FiniteHashing
end

section
open scoped BigOperators
open Finset PolynomialPSM.FiniteHashing

namespace PolynomialPSM.HashedTest

variable {Z H Y : Type} [Fintype Z] [Fintype H] [Fintype Y] [DecidableEq Y]

omit [Fintype H] [Fintype Y] in
theorem binMass_mono (hash : H → Z → Y) {p q : Z → ℝ} (h : ∀ z, p z ≤ q z) (a : H) (y : Y) :
    binMass hash p a y ≤ binMass hash q a y := by
  exact sum_le_sum (fun z _ => by by_cases hz : hash a z = y <;> simp [hz, h z])

omit [Fintype H] [Fintype Y] in
private theorem sum_bins_filter (hash : H → Z → Y) (p : Z → ℝ) (a : H) (s : Finset Y) :
    (∑ y ∈ s, binMass hash p a y) = ∑ z ∈ univ.filter (fun z => hash a z ∈ s), p z := by
  unfold binMass
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro z _
  simp [eq_comm]

private theorem smoothed_hash [Nonempty H] [Nonempty Y] (hash : H → Z → Y) (p : Z → ℝ)
    (cap ε : ℝ) (hc : UniformCollisions hash) (hn : ∀ z, 0 ≤ p z) (hp : ∑ z, p z = 1)
    (hcap : 0 ≤ cap) (hε : 0 ≤ ε) (hsize : (Fintype.card Y : ℝ) * cap ≤ ε ^ 2)
    (htrim : (∑ z ∈ univ.filter (fun z => cap < p z), p z) ≤ ε) :
    (∑ a, ∑ y, |binMass hash p a y - 1 / Fintype.card Y|) / Fintype.card H ≤ 3 * ε := by
  classical
  let w (z : Z) := if p z ≤ cap then p z else 0
  let M := ∑ z, w z
  let L : ℝ := Fintype.card H
  let K : ℝ := Fintype.card Y
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hw (z : Z) : 0 ≤ w z := by unfold w; split <;> simp [hn z]
  have hwle (z : Z) : w z ≤ p z := by unfold w; split <;> simp [hn z]
  have hwc (z : Z) : w z ≤ cap := by unfold w; split <;> assumption
  have hM : M ≤ 1 := by rw [← hp]; exact sum_le_sum (fun z _ => hwle z)
  have hDiff : 1 - M ≤ ε := by
    rw [← hp]
    change (∑ z, p z) - (∑ z, w z) ≤ _
    rw [← sum_sub_distrib]
    have hsub (z : Z) : p z - w z = if cap < p z then p z else 0 := by
      by_cases h : p z ≤ cap <;> simp [w, h, lt_of_not_ge, not_lt_of_ge]
    simp_rw [hsub, ← sum_filter]
    exact htrim
  let D := ∑ a, ∑ y, |binMass hash w a y - M / K|
  have hD : D / L ≤ ε := by
    have he := (leftover_bound hash w cap hc hw hwc hcap hM).trans hsize
    have hDnonneg : 0 ≤ D := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
    change (D / L) ^ 2 ≤ ε ^ 2 at he
    exact (sq_le_sq₀ (div_nonneg hDnonneg hL.le) hε).mp he
  have hTerms (a : H) (y : Y) : |binMass hash p a y - 1 / K| ≤
      (binMass hash p a y - binMass hash w a y) +
      |binMass hash w a y - M / K| + (1 - M) / K := by
    have ht := (abs_sub_le (binMass hash p a y) (binMass hash w a y) (1 / K)).trans
      (add_le_add_right (abs_sub_le (binMass hash w a y) (M / K) (1 / K)) _)
    rw [abs_of_nonneg (sub_nonneg.mpr (binMass_mono hash hwle a y)),
      abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hM hK.le)), neg_sub, ← sub_div, ← add_assoc] at ht
    exact ht
  change (∑ a, ∑ y, |binMass hash p a y - 1 / K|) / L ≤ _
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ ∑ a, ∑ y, ((binMass hash p a y - binMass hash w a y) +
        |binMass hash w a y - M / K| + (1 - M) / K) :=
      sum_le_sum (fun a _ => sum_le_sum (fun y _ => hTerms a y))
    _ = L * (1 - M) + D + L * (1 - M) := by
      simp_rw [sum_add_distrib, sum_sub_distrib, sum_binMass, hp, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hK.ne']
      dsimp [L, M, D]
      ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hDiff hL.le
      have h2 := (div_le_iff₀ hL).mp hD
      linarith

noncomputable def errorMass (hash : H → Z → Y) (test : H → Y → Bool) (p : Z → ℝ) (b : Bool) : ℝ :=
  (∑ a, ∑ y ∈ univ.filter (fun y => test a y ≠ b), binMass hash p a y) / Fintype.card H

/-- Hashing the heavy supports of the one-input laws gives a simultaneous test. When
every zero law has a small heavy tail, its hashed law is close to the same uniform law. -/
theorem exists_hashedTest {X : Type} [Fintype X] [Nonempty H] [Nonempty Y]
    (hash : H → Z → Y) (p : X → Z → ℝ) (label : X → Bool) (threshold cap ε : ℝ)
    (hc : UniformCollisions hash) (hn : ∀ x z, 0 ≤ p x z) (hp : ∀ x, ∑ z, p x z = 1)
    (hThreshold : 0 < threshold) (hcap : 0 ≤ cap) (hε : 0 ≤ ε)
    (hsize : (Fintype.card Y : ℝ) * cap ≤ ε ^ 2)
    (hUniform : (Fintype.card X : ℝ) / (threshold * Fintype.card Y) ≤ ε)
    (hzero : ∀ x, label x = false → (∑ z ∈ univ.filter (fun z => cap < p x z), p x z) ≤ ε)
    (hone : ∀ x, label x = true → (∑ z ∈ univ.filter (fun z => p x z < threshold), p x z) ≤ ε) :
    ∃ test : H → Y → Bool, (∀ x, errorMass hash test (p x) (label x) ≤ 4 * ε) ∧
      (∀ x, label x = false →
        (∑ a, ∑ y, |binMass hash (p x) a y - 1 / Fintype.card Y|) / Fintype.card H ≤ 3 * ε) := by
  classical
  let L : ℝ := Fintype.card H
  let K : ℝ := Fintype.card Y
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let large (x : X) := (univ : Finset Z).filter (fun z => threshold ≤ p x z)
  let one := (univ : Finset X).filter (fun x => label x = true)
  let accept (a : H) := one.biUnion (fun x => (large x).image (hash a))
  let test (a : H) (y : Y) := decide (y ∈ accept a)
  have hlarge (x : X) : ((large x).card : ℝ) ≤ 1 / threshold := by
    apply (le_div_iff₀ hThreshold).2
    calc
      _ = ∑ _z ∈ large x, threshold := by simp [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ large x, p x z := sum_le_sum (fun z hz => (mem_filter.mp hz).2)
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hn x z)).trans_eq (hp x)
  have hAccept (a : H) : ((accept a).card : ℝ) / K ≤ ε := by
    apply (div_le_iff₀ hK).mpr
    have hsub : ((accept a).card : ℝ) ≤ ∑ x ∈ one, (((large x).image (hash a)).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : (accept a).card ≤ _)
    calc
      _ ≤ ∑ x ∈ one, (((large x).image (hash a)).card : ℝ) := hsub
      _ ≤ ∑ _x ∈ one, 1 / threshold := sum_le_sum (fun x _ => by
        have hc : (((large x).image (hash a)).card : ℝ) ≤ ((large x).card : ℝ) := by exact_mod_cast card_image_le
        exact hc.trans (hlarge x))
      _ ≤ (Fintype.card X : ℝ) / threshold := by
        simp only [sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast ((card_le_univ one))) hThreshold.le
      _ ≤ _ := (div_le_iff₀ hK).mp (by simpa [div_div, K] using hUniform)
  have hClose (x : X) (hx : label x = false) :
      (∑ a, ∑ y, |binMass hash (p x) a y - 1 / K|) / L ≤ 3 * ε :=
    smoothed_hash hash (p x) cap ε hc (hn x) (hp x) hcap hε hsize (hzero x hx)
  refine ⟨test, ?_, hClose⟩
  intro x
  cases hx : label x with
  | false =>
    have hAccSet (a : H) : univ.filter (fun y => test a y ≠ false) = accept a := by
      ext y; simp [test]
    unfold errorMass
    simp_rw [hAccSet]
    apply (div_le_iff₀ hL).mpr
    have hPoint (a : H) : (∑ y ∈ accept a, binMass hash (p x) a y) ≤
        (∑ y, |binMass hash (p x) a y - 1 / K|) + ε := by
      calc
        _ ≤ ∑ y ∈ accept a, (|binMass hash (p x) a y - 1 / K| + 1 / K) := sum_le_sum (fun y _ => by
          linarith [le_abs_self (binMass hash (p x) a y - 1 / K)])
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div]
          exact add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)) (hAccept a)
    refine (sum_le_sum (fun a _ => hPoint a)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have h := (div_le_iff₀ hL).mp (hClose x hx)
    change _ + L * ε ≤ 4 * ε * L
    linarith
  | true =>
    have hReject (a : H) :
        (∑ y ∈ univ.filter (fun y => test a y ≠ true), binMass hash (p x) a y) ≤ ε := by
      rw [sum_bins_filter]
      have hSub : univ.filter (fun z => hash a z ∈ univ.filter (fun y => test a y ≠ true)) ⊆
          univ.filter (fun z => p x z < threshold) := by
        intro z hz
        have hn := (mem_filter.mp (mem_filter.mp hz).2).2
        refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge (fun h => hn ?_)⟩
        exact decide_eq_true (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩,
          mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩⟩)
      exact (sum_le_sum_of_subset_of_nonneg hSub (fun z _ _ => hn x z)).trans (hone x hx)
    unfold errorMass
    apply (div_le_iff₀ hL).mpr
    refine (sum_le_sum (fun a _ => hReject a)).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul]
    change L * ε ≤ 4 * ε * L
    nlinarith

end PolynomialPSM.HashedTest
end

section
open scoped BigOperators
open Finset PolynomialPSM.FiniteHashing PolynomialPSM.HashedTest

namespace PolynomialPSM.Experiment

noncomputable def law {ρ τ : Type} [Fintype ρ] (sample : ρ → τ) (t : τ) : ℝ :=
  (fiberCount sample t : ℝ) / Fintype.card ρ

theorem law_map {ρ τ υ : Type} [Fintype ρ] [Fintype τ]
    (sample : ρ → τ) (post : τ → υ) (y : υ) : by
    classical
    exact law (post ∘ sample) y = ∑ t ∈ univ.filter (fun t => post t = y), law sample t := by
  classical
  unfold law
  rw [Composition.fiberCount_map, Nat.cast_sum, sum_div]

private theorem law_keep_first {α β τ : Type} [Fintype α] [Fintype β] (f : α → β → τ) (a : α) (t : τ) :
    law (fun r : α × β => (r.1, f r.1 r.2)) (a, t) = law (f a) t / Fintype.card α := by
  unfold law
  rw [TapeSampler.count_keep_first, Fintype.card_prod, Nat.cast_mul, div_div, mul_comm]

theorem lawDistance_bound {ρ τ : Type} [Fintype ρ] [Fintype τ] [Nonempty ρ] (f g : ρ → τ) :
    (lawDistance f g : ℝ) / Fintype.card ρ ≤ ∑ t, |law f t - law g t| := by
  unfold lawDistance law
  rw [Nat.cast_sum, sum_div]
  apply sum_le_sum
  intro t _
  by_cases h : fiberCount g t ≤ fiberCount f t
  · rw [Nat.cast_sub h, sub_div]
    exact le_abs_self _
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (lt_of_not_ge h)), Nat.cast_zero, zero_div]
    exact abs_nonneg _

variable {X T Z H Y ρ : Type} [Fintype T] [Fintype Z] [Fintype H] [Fintype Y] [Fintype ρ]
  [DecidableEq Y]

def hashed (sample : X → ρ → T × Z) (hash : H → Z → Y) (x : X) (r : H × ρ) : H × (T × Y) :=
  (r.1, (sample x r.2).1, hash r.1 (sample x r.2).2)

omit [Fintype Y] in
private theorem law_hashed (sample : X → ρ → T × Z) (hash : H → Z → Y) (p : X → T → Z → ℝ)
    (hs : ∀ x t z, law (sample x) (t, z) = p x t z / Fintype.card T) (x : X) (a : H) (t : T) (y : Y) :
    law (hashed sample hash x) (a, t, y) = binMass hash (p x t) a y / ((Fintype.card T : ℝ) * Fintype.card H) := by
  classical
  let post (z : T × Z) := (z.1, hash a z.2)
  have h : law (hashed sample hash x) (a, t, y) = law (post ∘ sample x) (t, y) / Fintype.card H :=
    law_keep_first (fun a r => ((sample x r).1, hash a (sample x r).2)) a (t, y)
  rw [h, law_map, sum_filter, Fintype.sum_prod_type]
  simp only [post, Prod.mk.injEq, hs]
  have hrow (t' : T) :
      (∑ z, if t' = t ∧ hash a z = y then p x t' z / Fintype.card T else 0) =
        if t' = t then binMass hash (p x t) a y / Fintype.card T else 0 := by
    by_cases ht : t' = t
    · subst t'
      simp only [true_and, if_true, binMass, sum_div, ite_div, zero_div]
    · simp [ht]
  simp_rw [hrow]
  simp [div_div]

private theorem average_test_error [Nonempty T] (sample : X → ρ → T × Z) (hash : H → Z → Y)
    (p : X → T → Z → ℝ) (hs : ∀ x t z, law (sample x) (t, z) = p x t z / Fintype.card T)
    (x : X) (test : T → H → Y → Bool) (b : Bool) :
    law (fun r => decide (test (hashed sample hash x r).2.1 (hashed sample hash x r).1
      (hashed sample hash x r).2.2 ≠ b)) true = (∑ t, errorMass hash (test t) (p x t) b) / Fintype.card T := by
  classical
  let post (y : H × (T × Y)) := decide (test y.2.1 y.1 y.2.2 ≠ b)
  change law (post ∘ hashed sample hash x) true = _
  rw [law_map, sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, post, law_hashed sample hash p hs]
  rw [sum_comm]
  simp only [errorMass, sum_filter, sum_div, decide_eq_true_eq, ite_div, zero_div, div_div,
    mul_comm (Fintype.card H : ℝ)]

/-- Average the conditional error and privacy bounds over the uniform released tape. -/
theorem hashed_quality [Nonempty ρ] [Nonempty T] [Nonempty H] [Nonempty Y]
    (sample : X → ρ → T × Z) (hash : H → Z → Y) (p : X → T → Z → ℝ)
    (hs : ∀ x t z, law (sample x) (t, z) = p x t z / Fintype.card T)
    (test : T → H → Y → Bool) (label : X → Bool) (ε : ℝ)
    (he : ∀ x t, errorMass hash (test t) (p x t) (label x) ≤ 4 * ε)
    (hp : ∀ x t, label x = false →
      (∑ a, ∑ y, |binMass hash (p x t) a y - 1 / Fintype.card Y|) / Fintype.card H ≤ 3 * ε) :
    (∀ x, law (fun r => decide (test (hashed sample hash x r).2.1 (hashed sample hash x r).1
        (hashed sample hash x r).2.2 ≠ label x)) true ≤ 4 * ε) ∧
    (∀ x x', label x = false → label x' = false →
      (lawDistance (hashed sample hash x) (hashed sample hash x') : ℝ) / Fintype.card (H × ρ) ≤ 6 * ε) := by
  let K : ℝ := Fintype.card T
  let L : ℝ := Fintype.card H
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  constructor
  · intro x
    rw [average_test_error sample hash p hs x test (label x)]
    exact (div_le_iff₀ hK).mpr (by
      calc
        _ ≤ ∑ _t : T, 4 * ε := sum_le_sum (fun t _ => he x t)
        _ = _ := by simp [K, nsmul_eq_mul, mul_comm])
  · intro x x' hx hx'
    apply (lawDistance_bound _ _).trans
    simp_rw [Fintype.sum_prod_type, law_hashed sample hash p hs, ← sub_div, abs_div]
    rw [abs_of_pos (mul_pos hK hL), sum_comm]
    have hFactor (t : T) :
        (∑ a, ∑ y, |binMass hash (p x t) a y - binMass hash (p x' t) a y| / (K * L)) =
          ((∑ a, ∑ y, |binMass hash (p x t) a y - binMass hash (p x' t) a y|) / L) / K := by
      rw [div_div, mul_comm L K]
      simp_rw [sum_div]
    change (∑ t, ∑ a, ∑ y, |binMass hash (p x t) a y - binMass hash (p x' t) a y| / (K * L)) ≤ _
    simp_rw [hFactor]
    rw [← sum_div]
    apply (div_le_iff₀ hK).mpr
    have hPoint (t : T) : (∑ a, ∑ y, |binMass hash (p x t) a y - binMass hash (p x' t) a y|) / L ≤ 6 * ε := by
      have hTerm (a : H) (y : Y) : |binMass hash (p x t) a y - binMass hash (p x' t) a y| ≤
          |binMass hash (p x t) a y - 1 / Fintype.card Y| + |binMass hash (p x' t) a y - 1 / Fintype.card Y| := by
        simpa only [abs_sub_comm (1 / (Fintype.card Y : ℝ))] using abs_sub_le
          (binMass hash (p x t) a y) (1 / Fintype.card Y) (binMass hash (p x' t) a y)
      have hSum := sum_le_sum (s := (univ : Finset H)) (fun a _ =>
        sum_le_sum (s := (univ : Finset Y)) (fun y _ => hTerm a y))
      simp_rw [sum_add_distrib] at hSum
      have h1 := (div_le_iff₀ hL).mp (hp x t hx)
      have h2 := (div_le_iff₀ hL).mp (hp x' t hx')
      apply (div_le_iff₀ hL).mpr
      linarith
    calc
      _ ≤ ∑ _t : T, 6 * ε := sum_le_sum (fun t _ => hPoint t)
      _ = _ := by simp [K, nsmul_eq_mul, mul_comm]

end PolynomialPSM.Experiment
end

section
open scoped BigOperators
open Finset PolynomialPSM.FiniteConcentration

namespace PolynomialPSM.TypicalSets

noncomputable def information (p : ℝ) : ℝ := -Real.log p / Real.log 2

noncomputable def inversePower (a : ℝ) : ℝ := Real.exp (-a * Real.log 2)

theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem inversePower_pos (a : ℝ) : 0 < inversePower a := Real.exp_pos _

theorem inversePower_antitone : Antitone inversePower := by
  intro a b hab
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) logTwo_pos.le)

theorem inversePower_add (a b : ℝ) : inversePower (a + b) = inversePower a * inversePower b := by
  unfold inversePower
  rw [← Real.exp_add]
  congr 1
  ring

theorem inversePower_nat (a : ℕ) : inversePower a = 1 / ((2 : ℝ) ^ a) := by
  unfold inversePower
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ)), one_div]

section Sample

variable {Z : Type} [Fintype Z] {r : ℕ}

omit [Fintype Z] in
private theorem product_information (p : Fin r → Z → ℝ) (z : Fin r → Z)
    (hp : productMass p z ≠ 0) : information (productMass p z) = ∑ i, information (p i (z i)) := by
  have hf (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) : p i (z i) ≠ 0 := by
    intro hi
    exact hp (prod_eq_zero (mem_univ i) hi)
  unfold information productMass
  rw [Real.log_prod hf]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_neg_distrib]

private theorem information_inversePower {p : ℝ} (hp : 0 < p) :
    p = inversePower (information p) := by
  unfold information inversePower
  rw [show -(-Real.log p / Real.log 2) * Real.log 2 = Real.log p by field_simp [logTwo_pos.ne'],
    Real.exp_log hp]

/-- An independent sample has little mass above the likelihood cutoff determined by
its entropy minus the tolerance. The individual laws may vary with the coordinate. -/
theorem heavy_tail (p : Fin r → Z → ℝ) (B H δ : ℝ)
    (hn : ∀ i z, 0 ≤ p i z) (hm : ∀ i, ∑ z, p i z = 1)
    (hMean : ∀ i, ∑ z, p i z * information (p i z) = H)
    (hInfo : ∀ i z, information (p i z) ∈ Set.Icc 0 B) (hH : H ∈ Set.Icc 0 B)
    (hB : 0 < B) (hd : 0 < δ) (hdB : δ ≤ B) : by
    classical
    exact (∑ z ∈ (univ : Finset (Fin r → Z)).filter
        (fun z => inversePower (r * (H - δ)) < productMass p z), productMass p z) ≤
      Real.exp (-(r : ℝ) * δ ^ 2 / (4 * B ^ 2)) := by
  classical
  let g (i : Fin r) (z : Z) := H - information (p i z)
  have hmean (i : Fin r) : ∑ z, p i z * g i z = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hm, hMean, one_mul, sub_self]
  have hg (i : Fin r) (z : Z) : |g i z| ≤ B := by
    have ⟨h0, h1⟩ := hInfo i z
    have ⟨h2, h3⟩ := hH
    exact abs_le.mpr ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hTail := upper_tail p g B δ hn hm hmean hg hB hd hdB
  apply le_trans _ hTail
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    have h := (mem_filter.mp hz).2
    have hpos := (inversePower_pos _).trans h
    have hi : information (productMass p z) < r * (H - δ) := by
      by_contra! hn
      have he := inversePower_antitone hn
      rw [← information_inversePower hpos] at he
      exact (not_le_of_gt h) he
    rw [product_information p z hpos.ne'] at hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · intro z _ _
    exact productMass_nonneg p hn z

/-- An independent sample has little mass below its entropy-plus-tolerance likelihood cutoff.
Zero-mass sequences contribute zero to the estimate. -/
theorem light_tail (p : Fin r → Z → ℝ) (B H δ : ℝ)
    (hn : ∀ i z, 0 ≤ p i z) (hm : ∀ i, ∑ z, p i z = 1)
    (hMean : ∀ i, ∑ z, p i z * information (p i z) = H)
    (hInfo : ∀ i z, information (p i z) ∈ Set.Icc 0 B) (hH : H ∈ Set.Icc 0 B)
    (hB : 0 < B) (hd : 0 < δ) (hdB : δ ≤ B) : by
    classical
    exact (∑ z ∈ (univ : Finset (Fin r → Z)).filter
        (fun z => productMass p z < inversePower (r * (H + δ))), productMass p z) ≤
      Real.exp (-(r : ℝ) * δ ^ 2 / (4 * B ^ 2)) := by
  classical
  let g (i : Fin r) (z : Z) := information (p i z) - H
  have hmean (i : Fin r) : ∑ z, p i z * g i z = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hm, hMean, one_mul, sub_self]
  have hg (i : Fin r) (z : Z) : |g i z| ≤ B := by
    have ⟨h0, h1⟩ := hInfo i z
    have ⟨h2, h3⟩ := hH
    exact abs_le.mpr ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hTail := upper_tail p g B δ hn hm hmean hg hB hd hdB
  let light := (univ : Finset (Fin r → Z)).filter (fun z => productMass p z < inversePower (r * (H + δ)))
  have hEq : (∑ z ∈ light, productMass p z) = ∑ z ∈ light.filter (fun z => 0 < productMass p z), productMass p z := by
    conv => rhs; rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : 0 < productMass p z
    · rw [if_pos hz]
    · rw [if_neg hz]
      exact le_antisymm (le_of_not_gt hz) (productMass_nonneg p hn z)
  change (∑ z ∈ light, productMass p z) ≤ _
  rw [hEq]
  apply le_trans _ hTail
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    have h := (mem_filter.mp (mem_filter.mp hz).1).2
    have hpos := (mem_filter.mp hz).2
    have hi : r * (H + δ) < information (productMass p z) := by
      by_contra! hn
      have he := inversePower_antitone hn
      rw [← information_inversePower hpos] at he
      exact (not_le_of_gt h) he
    rw [product_information p z hpos.ne'] at hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · intro z _ _
    exact productMass_nonneg p hn z

end Sample
end PolynomialPSM.TypicalSets
end

section
open scoped BigOperators
open Finset PolynomialPSM.BooleanCube PolynomialPSM.TypicalSets

namespace PolynomialPSM.OneSidedBounds

def informationBound (k : ℕ) : ℕ := 4 * (k + 1) ^ 2

def gapScale (k : ℕ) : ℕ := (k + 1) ^ 2 * 2 ^ k

noncomputable def tolerance (k : ℕ) : ℝ := 1 / (8 * (gapScale k : ℝ))

def repetitions (n precision k : ℕ) : ℕ :=
  512 * informationBound k ^ 2 * gapScale k ^ 2 * (n + 3 * (precision + 4) + 3)

theorem gapScale_pos (k : ℕ) : 0 < gapScale k := by unfold gapScale; positivity

theorem informationBound_pos (k : ℕ) : 0 < informationBound k := by unfold informationBound; positivity

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  have h : 0 < (gapScale k : ℝ) := by exact_mod_cast gapScale_pos k
  unfold tolerance
  positivity

theorem tolerance_le_one (k : ℕ) : tolerance k ≤ 1 := by
  have h : 1 ≤ (gapScale k : ℝ) := by exact_mod_cast gapScale_pos k
  unfold tolerance
  exact (div_le_one₀ (by linarith)).mpr (by linarith)

theorem logTwo_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

private theorem half_le_logTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), Real.log_inv (2 : ℝ)]

theorem information_range {k : ℕ} (hk : 2 ≤ k) (a : Cube (Fin k)) (z : OddSampler.OddCube (Fin k)) :
    information (OddSampler.mass a z) ∈ Set.Icc 0 (informationBound k : ℝ) := by
  have ha : ∑ v, OddSampler.mass a v = 1 := OddSampler.sum_mass (by simpa) a
  have hp := OddSampler.mass_nonneg a z
  have hpOne : OddSampler.mass a z ≤ 1 := by
    rw [← ha]
    exact single_le_sum (f := OddSampler.mass a) (fun z _ => OddSampler.mass_nonneg a z) (mem_univ z)
  refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp hpOne)) logTwo_pos.le, ?_⟩
  by_cases he : OddSampler.mass a z = 0
  · simp [information, he, informationBound]; positivity
  let den : ℝ := (k : ℝ) * 2 ^ (k - 2)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd : 0 < den := by dsimp [den]; positivity
  have hdist : 1 ≤ OddSampler.distance a z.val := by
    by_contra! ht
    have hz := Nat.lt_one_iff.mp ht
    simp [OddSampler.mass, hz] at he
  have hLower : 1 / den ≤ OddSampler.mass a z := by
    unfold OddSampler.mass
    simp only [Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdist) hd.le
  have hLog := Real.log_le_log (one_div_pos.mpr hd) hLower
  rw [Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub] at hLog
  have hDenLog : Real.log den ≤ (k : ℝ) * 2 := by
    unfold den
    rw [Real.log_mul hk'.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow]
    have hSub : (k - 2 : ℕ) ≤ k := Nat.sub_le ..
    have hSub' : ((k - 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hSub
    have h1 := Real.log_le_sub_one_of_pos hk'
    have h2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (k - 2)) logTwo_le_one
    linarith
  have hbound : (k : ℝ) * 2 ≤ (informationBound k : ℝ) * Real.log 2 := by
    unfold informationBound
    push_cast
    have hSquare : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ), hk'.le]
    calc
      _ ≤ 2 * (k + 1 : ℝ) ^ 2 := by linarith
      _ = (4 * (k + 1 : ℝ) ^ 2) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left half_le_logTwo (by positivity)
  exact (div_le_iff₀ logTwo_pos).2 ((neg_le.mpr hLog).trans (hDenLog.trans hbound))

theorem entropy_mean {k : ℕ} (a : Cube (Fin k)) :
    (∑ z : OddSampler.OddCube (Fin k), OddSampler.mass a z * information (OddSampler.mass a z)) =
      distanceEntropy k (decide (OddSampler.parity a = 0)) := by
  calc
    _ = ∑ z : OddSampler.OddCube (Fin k), -(OddSampler.mass a z * Real.log (OddSampler.mass a z)) / Real.log 2 := by
      apply sum_congr rfl
      intro z _
      unfold information
      ring
    _ = _ := by simpa only [Fintype.card_fin] using OddSampler.entropy_mass a

theorem entropy_range {k : ℕ} (hk : 2 ≤ k) (b : Bool) : distanceEntropy k b ∈ Set.Icc 0 (informationBound k : ℝ) := by
  let a : Cube (Fin k) := fun i => if i.val = 0 ∧ b = false then 1 else 0
  have h0 : 0 < k := by omega
  have ha : decide (OddSampler.parity a = 0) = b := by
    cases b with
    | false =>
      have ht : OddSampler.parity a = 1 := by
        unfold OddSampler.parity a
        rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin k)]
        · simp
        · intro i _ hi
          have hz : i.val ≠ 0 := fun e => hi (Fin.ext e)
          simp [hz]
        · simp
      simp [ht]
    | true => simp [OddSampler.parity, a]
  rw [← ha, ← entropy_mean a]
  have hm := OddSampler.sum_mass (a := a) (by simpa)
  constructor
  · exact sum_nonneg (fun z _ => mul_nonneg (OddSampler.mass_nonneg a z) (information_range hk a z).1)
  · calc
      _ ≤ ∑ z, OddSampler.mass a z * (informationBound k : ℝ) := sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_left (information_range hk a z).2 (OddSampler.mass_nonneg a z))
      _ = _ := by rw [← sum_mul, hm, one_mul]

theorem gap_bound (gap : EntropyGap) {k : ℕ} (hk : 2 ≤ k) :
    1 / (gapScale k : ℝ) ≤ distanceEntropy k true - distanceEntropy k false := by
  refine le_trans ?_ (gap k hk)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hden : 0 < (2 : ℝ) ^ (k - 2) * k * (k - 1 : ℕ) * Real.log 2 := by positivity
  apply one_div_le_one_div_of_le hden
  have hpow : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
  have hlin : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  unfold gapScale
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ (k - 2) * k * (k - 1 : ℕ) := mul_le_of_le_one_right (by positivity) logTwo_le_one
    _ ≤ (2 : ℝ) ^ k * (k + 1 : ℝ) * (k + 1 : ℝ) :=
      mul_le_mul (mul_le_mul hpow (by linarith) hk'.le (by positivity)) (by linarith)
        hk₁.le (by positivity)
    _ = _ := by ring

theorem tolerance_le_informationBound (k : ℕ) : tolerance k ≤ (informationBound k : ℝ) :=
  (tolerance_le_one k).trans (by exact_mod_cast informationBound_pos k)

private theorem pow_two_eq_exp (j : ℕ) : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]

/-- A hash length between the two typical-set rates. The constants leave slack for
the union over all inputs, the smoothing loss, and rounding to a whole bit. -/
theorem exists_hashLength (gap : EntropyGap) {k : ℕ} (hk : 2 ≤ k) (n precision : ℕ) :
    let r := repetitions n precision k
    let δ := tolerance k
    let ε := inversePower (precision + 4 : ℕ)
    let threshold := inversePower (r * (distanceEntropy k false + δ))
    let cap := inversePower (r * (distanceEntropy k true - δ))
    ∃ m : ℕ, m ≤ r * (informationBound k + 1) + n + precision + 5 ∧
      Real.exp (-(r : ℝ) * δ ^ 2 / (4 * (informationBound k : ℝ) ^ 2)) ≤ ε ∧
      (2 : ℝ) ^ m * cap ≤ ε ^ 2 ∧ (2 : ℝ) ^ n / (threshold * (2 : ℝ) ^ m) ≤ ε := by
  let r := repetitions n precision k
  let δ := tolerance k
  let B : ℝ := informationBound k
  let G : ℝ := gapScale k
  let b : ℕ := precision + 4
  let W : ℝ := n + 3 * b + 3
  let low := distanceEntropy k false
  let high := distanceEntropy k true
  let T : ℝ := r * (low + δ) + n + b
  let m := ⌈T⌉₊
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast informationBound_pos k
  have hG : 1 ≤ G := by dsimp [G]; exact_mod_cast gapScale_pos k
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hG' : 0 < G := zero_lt_one.trans_le hG
  have hd : 0 < δ := tolerance_pos k
  have hd1 : δ ≤ 1 := tolerance_le_one k
  have hr : (r : ℝ) = 512 * B ^ 2 * G ^ 2 * W := by
    dsimp [r, repetitions, B, G, W, b]; push_cast; ring
  have hT : 0 ≤ T := by
    have hl : 0 ≤ low := (entropy_range hk false).1
    dsimp [T]
    positivity
  have hm₁ : T ≤ m := Nat.le_ceil T
  have hm₂ : (m : ℝ) < T + 1 := Nat.ceil_lt_add_one hT
  have hGap : 1 / G ≤ high - low := gap_bound gap hk
  have hDelta : 1 / G = 8 * δ := by
    dsimp [δ, tolerance, G]
    field_simp [show (gapScale k : ℝ) ≠ 0 from hG'.ne']
  have hWidth : (r : ℝ) * (high - low - 2 * δ) ≥ (n : ℝ) + 3 * b + 1 := by
    have h' : 1 / (4 * G) ≤ high - low - 2 * δ := by
      rw [show 1 / (4 * G) = 2 * δ by
        dsimp [G, δ, tolerance]
        field_simp [show (gapScale k : ℝ) ≠ 0 from hG'.ne']; norm_num]
      linarith
    calc
      _ ≤ W := by dsimp [W]; linarith
      _ ≤ (128 * B ^ 2 * G) * W := by
        apply le_mul_of_one_le_left (by dsimp [W]; positivity)
        have hb2 : 1 ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
        calc
          1 ≤ 128 * (1 : ℝ) ^ 2 * 1 := by norm_num
          _ ≤ _ := by gcongr
      _ = (r : ℝ) * (1 / (4 * G)) := by rw [hr]; field_simp [hG'.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
  have hmTop : (m : ℝ) + 2 * b ≤ r * (high - δ) := by dsimp [T] at hm₂; linarith
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · have hl : low ≤ B := (entropy_range hk false).2
    have hBound : (m : ℝ) ≤ r * (B + 1) + n + precision + 5 := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hl hd1) (Nat.cast_nonneg (α := ℝ) r)
      dsimp [T, b] at hm₂
      push_cast at hm₂
      linarith
    dsimp [B, r] at hBound
    exact_mod_cast hBound
  · have hExp : (r : ℝ) * δ ^ 2 / (4 * B ^ 2) = 2 * W := by
      rw [hr]
      change 512 * B ^ 2 * G ^ 2 * W * (1 / (8 * G)) ^ 2 / (4 * B ^ 2) = 2 * W
      field_simp [hB'.ne', hG'.ne']; ring
    change Real.exp (-(r : ℝ) * δ ^ 2 / (4 * B ^ 2)) ≤ inversePower (b : ℝ)
    rw [neg_mul, neg_div, hExp]
    apply Real.exp_le_exp.mpr
    have hb : b * Real.log 2 ≤ (b : ℝ) := mul_le_of_le_one_right (by positivity) logTwo_le_one
    dsimp [W, inversePower]
    linarith
  · have hProd : (2 : ℝ) ^ m * inversePower (r * (high - δ)) = inversePower (r * (high - δ) - m) := by
      rw [pow_two_eq_exp]
      unfold inversePower
      rw [← Real.exp_add]
      congr 1
      ring
    change (2 : ℝ) ^ m * inversePower (r * (high - δ)) ≤ inversePower (b : ℝ) ^ 2
    rw [hProd, pow_two, ← inversePower_add]
    apply inversePower_antitone
    linarith
  · have hRatio : (2 : ℝ) ^ n / (inversePower (r * (low + δ)) * (2 : ℝ) ^ m) =
        inversePower ((m : ℝ) - n - r * (low + δ)) := by
      rw [pow_two_eq_exp n, pow_two_eq_exp m]
      unfold inversePower
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    change (2 : ℝ) ^ n / (inversePower (r * (low + δ)) * (2 : ℝ) ^ m) ≤ inversePower (b : ℝ)
    rw [hRatio]
    apply inversePower_antitone
    dsimp [T] at hm₁
    linarith

end PolynomialPSM.OneSidedBounds
end

section
open scoped BigOperators
open Finset PolynomialPSM.BooleanCube PolynomialPSM.TapeSampler PolynomialPSM.FiniteHashing
open PolynomialPSM.FiniteConcentration PolynomialPSM.OneSidedBounds PolynomialPSM.TypicalSets

namespace PolynomialPSM.OneSidedExperiment

abbrev Tapes (n r d : ℕ) := Fin d → Tape n r
abbrev Strings (k d : ℕ) := Fin d → OddSampler.OddCube (Fin k)
abbrev Keys (k d m : ℕ) := BinaryMatrix (Fin d × Fin k) (Fin m)
abbrev Seeds (n r k d m : ℕ) := Keys k d m × (Fin d → Seed n r k)
abbrev View (n r d k m : ℕ) := Keys k d m × (Tapes n r d × Cube (Fin m))

noncomputable def repeated {n r k d : ℕ} (hk : 2 ≤ k) (A : Answers n r) (x : Bits n)
    (s : Fin d → Seed n r k) : Tapes n r d × Strings k d :=
  (fun i => (sample hk A x (s i)).1, fun i => (sample hk A x (s i)).2)

def flatten {k d : ℕ} (z : Strings k d) : Cube (Fin d × Fin k) := fun a => (z a.1).val a.2

theorem flatten_injective (k d : ℕ) : Function.Injective (flatten (k := k) (d := d)) := by
  intro x y h
  funext i
  apply Subtype.ext
  funext j
  exact congrFun h (i, j)

def hashStrings {k d m : ℕ} (a : Keys k d m) (z : Strings k d) : Cube (Fin m) := binaryHash a (flatten z)

theorem hashStrings_uniform {k d m : ℕ} : UniformCollisions (hashStrings (k := k) (d := d) (m := m)) := by
  intro x y hxy
  exact binaryHash_uniform (flatten x) (flatten y) (fun h => hxy (flatten_injective k d h))

noncomputable def revealed {n r k d m : ℕ} (hk : 2 ≤ k) (A : Answers n r) (x : Bits n)
    (s : Seeds n r k d m) : View n r d k m := Experiment.hashed (repeated hk A) hashStrings x s

noncomputable def weight {n r k d : ℕ} (A : Answers n r) (x : Bits n) (t : Tapes n r d)
    (i : Fin d) (z : OddSampler.OddCube (Fin k)) : ℝ := OddSampler.mass (reconstructed A x (t i)) z

private theorem repeated_count {n r k d : ℕ} (hk : 2 ≤ k) (A : Answers n r) (x : Bits n)
    (t : Tapes n r d) (z : Strings k d) :
    fiberCount (repeated hk A x) (t, z) = ∏ i, OddSampler.distance (reconstructed A x (t i)) (z i).val := by
  let e : (Fin d → Tape n r × OddSampler.OddCube (Fin k)) ≃ Tapes n r d × Strings k d := {
    toFun := fun p => (fun i => (p i).1, fun i => (p i).2)
    invFun := fun p i => (p.1 i, p.2 i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f' (s : Fin d → Seed n r k) (i : Fin d) := sample hk A x (s i)
  have hf : repeated hk A x = fun s => e (f' s) := rfl
  rw [hf, fiberCount_equiv, show e.symm (t, z) = (fun i => (t i, z i)) from rfl,
    count_pi d (fun _ => sample hk A x), Finset.prod_congr rfl (fun i _ => sample_count hk A x (t i) (z i))]

theorem repeated_law {n r k d : ℕ} (hk : 2 ≤ k) (A : Answers n r) (x : Bits n)
    (t : Tapes n r d) (z : Strings k d) :
    Experiment.law (repeated hk A x) (t, z) = productMass (weight A x t) z / Fintype.card (Tapes n r d) := by
  classical
  unfold Experiment.law productMass weight OddSampler.mass
  rw [repeated_count hk A x t z, Nat.cast_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, Seed, ServerSeed, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_mul]
  rw [Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin, div_div, ← mul_pow]
  simp only [Nat.cast_ofNat, mul_comm]

/-- The referee's test for the repeated sampling experiment. Its input contains the
public tape and hash key, together with the hash of the hidden sample strings. -/
theorem exists_revealed_test {n r k : ℕ} (A : Answers n r) (hkr : r < k) (hk : 2 ≤ k)
    (f : Bits n → Bool) (hA : ∀ x t, (∑ j, A.shifted j (shiftBlock x j t)) + A.last t = if f x then 1 else 0)
    (gap : EntropyGap) (precision : ℕ) :
    let d := repetitions n precision k
    let ε := inversePower (precision + 4 : ℕ)
    ∃ m : ℕ, m ≤ d * (informationBound k + 1) + n + precision + 5 ∧
      ∃ decode : View n r d k m → Bool,
        (∀ x, Experiment.law (fun s => decide (decode (revealed hk A x s) ≠ f x)) true ≤ 4 * ε) ∧
        (∀ x y, f x = false → f y = false →
          (lawDistance (revealed (d := d) (m := m) hk A x) (revealed hk A y) : ℝ) /
            Fintype.card (Seeds n r k d m) ≤ 6 * ε) := by
  classical
  let d := repetitions n precision k
  let ε := inversePower (precision + 4 : ℕ)
  let B : ℝ := informationBound k
  have hBpos : 0 < B := by dsimp [B]; exact_mod_cast informationBound_pos k
  let δ := tolerance k
  let cap := inversePower (d * (distanceEntropy k true - δ))
  let threshold := inversePower (d * (distanceEntropy k false + δ))
  obtain ⟨m, hm, hTail, hCap, hThreshold⟩ := exists_hashLength gap hk n precision
  let hash : Keys k d m → Strings k d → Cube (Fin m) := hashStrings
  have hNonneg (x : Bits n) (t : Tapes n r d) : ∀ i (z : OddSampler.OddCube (Fin k)), 0 ≤ weight A x t i z :=
    fun i z => OddSampler.mass_nonneg (reconstructed A x (t i)) z
  have hTotal (x : Bits n) (t : Tapes n r d) : ∀ i, ∑ z : OddSampler.OddCube (Fin k), weight A x t i z = 1 :=
    fun _ => OddSampler.sum_mass (by simpa) _
  have hInfo (x : Bits n) (t : Tapes n r d) : ∀ i (z : OddSampler.OddCube (Fin k)),
      information (weight A x t i z) ∈ Set.Icc 0 B :=
    fun _ _ => information_range hk _ _
  have hMean (x : Bits n) (t : Tapes n r d) (i : Fin d) :
      ∑ z : OddSampler.OddCube (Fin k), weight A x t i z * information (weight A x t i z) =
        distanceEntropy k (!f x) := by
    unfold weight
    rw [entropy_mean, reconstructed_parity A hkr f hA]
    cases f x <;> simp [show (1 : Bit) ≠ 0 by decide]
  let p (x : Bits n) (t : Tapes n r d) : Strings k d → ℝ := productMass (weight A x t)
  have hzero (t : Tapes n r d) (x : Bits n) (hx : f x = false) :
      (∑ z ∈ univ.filter (fun z => cap < p x t z), p x t z) ≤ ε := by
    have he (i) : ∑ z : OddSampler.OddCube (Fin k), weight A x t i z * information (weight A x t i z) =
        distanceEntropy k true := by
      simpa [hx] using hMean x t i
    exact (heavy_tail (weight A x t) B _ δ (hNonneg x t) (hTotal x t) he (hInfo x t) (entropy_range hk true)
      hBpos (tolerance_pos k) (tolerance_le_informationBound k)).trans hTail
  have hone (t : Tapes n r d) (x : Bits n) (hx : f x = true) :
      (∑ z ∈ univ.filter (fun z => p x t z < threshold), p x t z) ≤ ε := by
    have he (i) : ∑ z : OddSampler.OddCube (Fin k), weight A x t i z * information (weight A x t i z) =
        distanceEntropy k false := by
      simpa [hx] using hMean x t i
    exact (light_tail (weight A x t) B _ δ (hNonneg x t) (hTotal x t) he (hInfo x t) (entropy_range hk false)
      hBpos (tolerance_pos k) (tolerance_le_informationBound k)).trans hTail
  have htest (t : Tapes n r d) : ∃ test : Keys k d m → Cube (Fin m) → Bool,
      (∀ x, HashedTest.errorMass hash test (p x t) (f x) ≤ 4 * ε) ∧
      (∀ x, f x = false →
        (∑ a, ∑ y, |binMass hash (p x t) a y - 1 / Fintype.card (Cube (Fin m))|) /
          Fintype.card (Keys k d m) ≤ 3 * ε) := by
    apply HashedTest.exists_hashedTest hash (fun x => p x t) f threshold cap ε hashStrings_uniform
      (fun x => productMass_nonneg _ (hNonneg x t)) (fun x => sum_productMass _ (hTotal x t))
      (inversePower_pos _) (inversePower_pos _).le (inversePower_pos _).le _ _ (hzero t) (hone t)
    · simpa [ZMod.card, cap, ε, d, δ] using hCap
    · simpa [Bits, ZMod.card, threshold, ε, d, δ] using hThreshold
  choose test hError hPrivate using htest
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨m, hm, fun v => test v.2.1 v.1 v.2.2, ?_, ?_⟩
  exacts [
    (Experiment.hashed_quality (repeated hk A) hash p (repeated_law hk A) test f ε
      (fun x t => hError t x) (fun x t => hPrivate t x)).1,
    (Experiment.hashed_quality (repeated hk A) hash p (repeated_law hk A) test f ε
      (fun x t => hError t x) (fun x t => hPrivate t x)).2]

end PolynomialPSM.OneSidedExperiment
end

section
open scoped BigOperators

namespace PolynomialPSM.MaskedLookup

variable {G M : Type} [AddCommGroup G] [AddCommGroup M] {n : ℕ}

private def prefixSum (w : Fin n → G) (k : ℕ) : G :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i

private theorem prefix_step (w : Fin n → G) (i : Fin n) :
    prefixSum w (i.val + 1) = prefixSum w i.val + w i := by
  classical
  unfold prefixSum
  have h : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    have he : j = i ↔ j.val = i.val := Fin.ext_iff
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, he]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

private def tables (u : Fin n → G → M) (terminal : G → M) : Fin (n + 1) → G → M :=
  Fin.snoc (α := fun _ => G → M) u terminal

/-- Player `i` sends the difference of two tables, shifted by its masked index. -/
def shares (w : Fin n → G) (terminal : G → M) (u : Fin n → G → M) : Fin n → G → M :=
  fun i t => tables u terminal i.succ t - u i (t - w i)

private theorem shares_injective (w : Fin n → G) (terminal : G → M) :
    Function.Injective (shares w terminal) := by
  intro u v h
  have htable (j : Fin (n + 1)) : tables u terminal j = tables v terminal j := by
    induction j using Fin.reverseInduction with
    | last => simp [tables]
    | cast i ih =>
      funext t
      have hv := congrFun (congrFun h i) (t + w i)
      change tables u terminal i.succ (t + w i) - u i (t + w i - w i) =
        tables v terminal i.succ (t + w i) - v i (t + w i - w i) at hv
      rw [ih, add_sub_cancel_right] at hv
      simpa only [sub_right_inj, tables, Fin.snoc_castSucc] using hv
  funext i
  simpa [tables] using htable i.castSucc

private noncomputable def sharesEquiv [Finite G] [Finite M] (w : Fin n → G)
    (terminal : G → M) : (Fin n → G → M) ≃ (Fin n → G → M) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (shares_injective w terminal))

private theorem sum_differences (a : Fin (n + 1) → M) :
    (∑ i : Fin n, (a i.succ - a i.castSucc)) = a (Fin.last n) - a 0 := by
  rw [Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ a
  have ht := Fin.sum_univ_castSucc a
  rw [← sub_eq_iff_eq_add.mpr hs, ← sub_eq_iff_eq_add'.mpr ht]
  abel

/-- Every table is evaluated at the sum of the masked indices through its sender. -/
def sumShares (w : Fin n → G) (v : Fin n → G → M) : M :=
  ∑ i : Fin n, v i (prefixSum w (i.val + 1))

theorem decode_shares (w : Fin n → G) (terminal : G → M) (u : Fin n → G → M) :
    tables u terminal 0 0 + sumShares w (shares w terminal u) = terminal (∑ i, w i) := by
  let a (i : Fin (n + 1)) := tables u terminal i (prefixSum w i.val)
  have hstep (i : Fin n) : shares w terminal u i (prefixSum w (i.val + 1)) =
      a i.succ - a i.castSucc := by
    simp only [shares, a, Fin.val_succ, Fin.val_castSucc]
    rw [prefix_step w i, add_sub_cancel_right]
    simp [tables]
  have hzero : a 0 = tables u terminal 0 0 := by simp [a, prefixSum]
  have hlast : a (Fin.last n) = terminal (∑ i, w i) := by
    simp [a, tables, prefixSum, Finset.filter_true_of_mem, Fin.is_lt]
  rw [sumShares, Finset.sum_congr rfl (fun i _ => hstep i), sum_differences, hzero, hlast]
  abel

/-- Each sender has one independent index mask and one independent table mask. -/
abbrev Seed (G M : Type) (n : ℕ) := (Fin n → G) × (Fin n → G → M)

abbrev View (G M : Type) (n : ℕ) := (Fin n → G) × (Fin n → G → M) × M

private def indices (d p : Fin n → G) : Fin n → G := fun i => d i + p i

private def shiftedTable (table : G → M) (p : Fin n → G) : G → M :=
  fun t => table (t - ∑ i, p i)

def view (d : Fin n → G) (table : G → M) (s : Seed G M n) : View G M n :=
  let terminal := shiftedTable table s.1
  (indices d s.1, shares (indices d s.1) terminal s.2, tables s.2 terminal 0 0)

def decode (v : View G M n) : M := v.2.2 + sumShares v.1 v.2.1

/-- For a nonempty chain, a sender can form its part of the view from its own index.
The starting scalar depends only on the mask seed. -/
def message (i : Fin (n + 1)) (d : G) (table : G → M) (s : Seed G M (n + 1)) :
    G × (G → M) × M :=
  let w := d + s.1 i
  (w, shares (fun _ => w) (shiftedTable table s.1) s.2 i, s.2 0 0)

theorem message_eq_view (i : Fin (n + 1)) (d : Fin (n + 1) → G) (table : G → M)
    (s : Seed G M (n + 1)) :
    message i (d i) table s = ((view d table s).1 i, (view d table s).2.1 i, (view d table s).2.2) := by
  simp [message, view, indices, tables]
  rfl

/-- Only the last sender needs the lookup table. -/
theorem message_eq_of_ne_last (i : Fin (n + 1)) (hi : i ≠ Fin.last n) (d : G)
    (table table' : G → M) (s : Seed G M (n + 1)) :
    message i d table s = message i d table' s := by
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast j =>
    have hj : j.castSucc.succ = (j.succ.castSucc : Fin (n + 2)) := by ext; rfl
    have he : shares (fun _ => d + s.1 j.castSucc) (shiftedTable table s.1) s.2 j.castSucc =
        shares (fun _ => d + s.1 j.castSucc) (shiftedTable table' s.1) s.2 j.castSucc := by
      funext t
      unfold shares
      rw [hj]
      simp only [tables, Fin.snoc_castSucc]
    simp only [message, he]

theorem decode_view (d : Fin n → G) (table : G → M) (s : Seed G M n) :
    decode (view d table s) = table (∑ i, d i) := by
  rw [decode, view, decode_shares]
  simp [indices, shiftedTable, Finset.sum_add_distrib]

/-- The masked indices and difference tables are jointly uniform coordinates. -/
noncomputable def uniformCoordinates [Finite G] [Finite M] (d : Fin n → G)
    (table : G → M) : Seed G M n ≃ Seed G M n where
  toFun s := ((view d table s).1, (view d table s).2.1)
  invFun s :=
    let p := fun i => s.1 i - d i
    (p, (sharesEquiv s.1 (shiftedTable table p)).symm s.2)
  left_inv := by
    rintro ⟨p, u⟩
    have hp : (fun i => indices d p i - d i) = p := by
      funext i
      simp [indices]
    change ((fun i => indices d p i - d i),
      (sharesEquiv (indices d p) (shiftedTable table (fun i => indices d p i - d i))).symm
        (shares (indices d p) (shiftedTable table p) u)) = (p, u)
    rw [hp]
    congr 1
    exact (sharesEquiv (indices d p) (shiftedTable table p)).symm_apply_apply u
  right_inv := by
    rintro ⟨w, v⟩
    let p := fun i => w i - d i
    have hw : indices d p = w := by
      funext i
      simp [indices, p]
    change (indices d p, shares (indices d p) (shiftedTable table p)
      ((sharesEquiv w (shiftedTable table p)).symm v)) = (w, v)
    rw [hw]
    congr 1
    exact (sharesEquiv w (shiftedTable table p)).apply_symm_apply v

def render (output : M) (coordinates : Seed G M n) : View G M n :=
  (coordinates.1, coordinates.2, output - sumShares coordinates.1 coordinates.2)

theorem view_eq_render [Finite G] [Finite M] (d : Fin n → G) (table : G → M)
    (s : Seed G M n) :
    view d table s = render (table (∑ i, d i)) (uniformCoordinates d table s) := by
  have h := decode_view d table s
  rw [decode, ← eq_sub_iff_add_eq] at h
  change ((view d table s).1, (view d table s).2.1, (view d table s).2.2) = _
  exact congrArg (fun c => ((view d table s).1, (view d table s).2.1, c)) h

/-- Lookups with the same selected entry have identical full views after a permutation of seeds. -/
theorem view_equiv [Finite G] [Finite M] (d d' : Fin n → G) (table table' : G → M)
    (h : table (∑ i, d i) = table' (∑ i, d' i)) :
    ∃ e : Seed G M n ≃ Seed G M n, ∀ s, view d table s = view d' table' (e s) := by
  let e := (uniformCoordinates d table).trans (uniformCoordinates d' table').symm
  refine ⟨e, fun s => ?_⟩
  rw [view_eq_render d table, view_eq_render d' table', h]
  simp [e]

/-- Equality of fiber counts is exact privacy for the uniform mask seed. -/
theorem view_private [Fintype G] [Fintype M] (d d' : Fin n → G) (table table' : G → M)
    (h : table (∑ i, d i) = table' (∑ i, d' i)) (t : View G M n) : by
    classical
    exact fiberCount (view d table) t = fiberCount (view d' table') t := by
  classical
  obtain ⟨e, he⟩ := view_equiv d d' table table' h
  unfold fiberCount
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (e.subtypeEquiv (fun s => by simpa using congrArg (· = t) (he s)))

end PolynomialPSM.MaskedLookup
end

section
open scoped BigOperators

namespace PolynomialPSM

/-- The transcript chosen by an equality test against a hidden shared guess. -/
def switchSelected {n : ℕ} {m : Fin n → ℕ} (x guess : Bits n)
    (normal : (i : Fin n) → Bool → Bits (m i)) (correction : (i : Fin n) → Bits (m i)) :
    (i : Fin n) → Bits (m i) := if x = guess then correction else fun i => normal i (x i)

namespace PrivateSwitch

abbrev indexBits (n : ℕ) : ℕ := (n + 1).log2 + 1
abbrev modulus (n : ℕ) : ℕ := 2 ^ indexBits n
abbrev Index (n : ℕ) := ZMod (modulus n)

instance (n : ℕ) : NeZero (modulus n) := ⟨pow_ne_zero _ (by decide)⟩

private theorem modulus_gt (n : ℕ) : n + 1 < modulus n := Nat.lt_log2_self

theorem modulus_le (n : ℕ) : modulus n ≤ 2 * (n + 1) := by
  unfold modulus indexBits
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

def mismatch {n : ℕ} (a b : Bool) : Index n :=
  ((if a = b then 0 else 1 : ℕ) : Index n)

theorem sum_mismatch_eq_zero {n : ℕ} (x guess : Bits (n + 1)) :
    (∑ i, mismatch (n := n) (x i) (guess i)) = 0 ↔ x = guess := by
  let d (i : Fin (n + 1)) : ℕ := if x i = guess i then 0 else 1
  change (∑ i, (d i : Index n)) = 0 ↔ _
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hdvd
    have hbound : (∑ i, d i) ≤ n + 1 := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (f := d) (g := fun _ : Fin (n + 1) => 1)
        (fun i _ => by dsimp [d]; split <;> omega))
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (hbound.trans_lt (modulus_gt n))
    funext i
    by_contra hne
    have hi : d i ≤ ∑ j, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    simp [d, hne, hzero] at hi
  · rintro rfl
    simp [d]

noncomputable def bit : Bool ≃ ZMod 2 := Fintype.equivOfCardEq (by simp [ZMod.card])

variable {n : ℕ}

private abbrev Wire (m : Fin (n + 1) → ℕ) := Σ i, Fin (m i)
abbrev WireSeed (n : ℕ) := MaskedLookup.Seed (Index n) (ZMod 2) (n + 1)
abbrev WireView (n : ℕ) := MaskedLookup.View (Index n) (ZMod 2) (n + 1)
abbrev WireMessage (n : ℕ) := Index n × (Index n → ZMod 2) × ZMod 2

private def order {m : Fin (n + 1) → ℕ} (w : Wire m) : Fin (n + 1) ≃ Fin (n + 1) :=
  Equiv.swap w.1 (Fin.last n)

private theorem order_owner {m : Fin (n + 1) → ℕ} (w : Wire m) : order w w.1 = Fin.last n :=
  Equiv.swap_apply_left _ _

private def increments {m : Fin (n + 1) → ℕ} (w : Wire m) (x guess : Bits (n + 1))
    (j : Fin (n + 1)) : Index n := mismatch (x ((order w).symm j)) (guess ((order w).symm j))

private theorem sum_increments_eq_zero {m : Fin (n + 1) → ℕ} (w : Wire m) (x guess : Bits (n + 1)) :
    (∑ j, increments w x guess j) = 0 ↔ x = guess := by
  rw [show (∑ j, increments w x guess j) = ∑ i, mismatch (n := n) (x i) (guess i) from
    (order w).symm.sum_comp (fun i => mismatch (n := n) (x i) (guess i))]
  exact sum_mismatch_eq_zero x guess

private noncomputable def table (ordinary correction : Bool) (i : Index n) : ZMod 2 :=
  bit (if i = 0 then correction else ordinary)

private def assemble {m : Fin (n + 1) → ℕ} (views : Wire m → WireView n)
    (i : Fin (n + 1)) (w : Wire m) : WireMessage n :=
  ((views w).1 (order w i), (views w).2.1 (order w i), (views w).2.2)

private def extract {m : Fin (n + 1) → ℕ} (messages : Fin (n + 1) → Wire m → WireMessage n)
    (w : Wire m) : WireView n :=
  (fun j => (messages ((order w).symm j) w).1,
    fun j => (messages ((order w).symm j) w).2.1,
    (messages ((order w).symm 0) w).2.2)

private theorem extract_assemble {m : Fin (n + 1) → ℕ} (v : Wire m → WireView n) (w : Wire m) :
    extract (assemble v) w = v w := by simp [extract, assemble]

private noncomputable def outgoing {m : Fin (n + 1) → ℕ} (i : Fin (n + 1)) (xi : Bool)
    (guess : Bits (n + 1)) (normal : (j : Fin (n + 1)) → Bool → Bits (m j))
    (correction : (j : Fin (n + 1)) → Bits (m j)) (seeds : Wire m → WireSeed n)
    (w : Wire m) : WireMessage n :=
  let ordinary := if h : w.1 = i then normal i xi (h ▸ w.2) else false
  MaskedLookup.message (order w i) (mismatch xi (guess i)) (table ordinary (correction w.1 w.2)) (seeds w)

private noncomputable def views {m : Fin (n + 1) → ℕ} (x guess : Bits (n + 1))
    (normal : (i : Fin (n + 1)) → Bool → Bits (m i)) (correction : (i : Fin (n + 1)) → Bits (m i))
    (seeds : Wire m → WireSeed n) (w : Wire m) : WireView n :=
  MaskedLookup.view (increments w x guess) (table (normal w.1 (x w.1) w.2) (correction w.1 w.2)) (seeds w)

private theorem outgoing_eq_assemble {m : Fin (n + 1) → ℕ} (x guess : Bits (n + 1))
    (normal : (i : Fin (n + 1)) → Bool → Bits (m i)) (correction : (i : Fin (n + 1)) → Bits (m i))
    (seeds : Wire m → WireSeed n) (i : Fin (n + 1)) (w : Wire m) :
    outgoing i (x i) guess normal correction seeds w = assemble (views x guess normal correction seeds) i w := by
  have hinc : increments w x guess (order w i) = mismatch (x i) (guess i) := by simp [increments]
  unfold assemble views
  rw [← MaskedLookup.message_eq_view, hinc]
  by_cases h : w.1 = i
  · subst i
    simp [outgoing]
  · have hlast : order w i ≠ Fin.last n := by
      rw [← order_owner w]
      exact fun he => h ((order w).injective he).symm
    unfold outgoing
    exact MaskedLookup.message_eq_of_ne_last _ hlast _ _ _ _

private theorem decode_views {m : Fin (n + 1) → ℕ} (x guess : Bits (n + 1))
    (normal : (i : Fin (n + 1)) → Bool → Bits (m i)) (correction : (i : Fin (n + 1)) → Bits (m i))
    (seeds : Wire m → WireSeed n) (w : Wire m) :
    MaskedLookup.decode (views x guess normal correction seeds w) =
      bit (switchSelected x guess normal correction w.1 w.2) := by
  simp only [views, MaskedLookup.decode_view, table, sum_increments_eq_zero, switchSelected]
  split <;> rfl

private noncomputable def coordinates {m : Fin (n + 1) → ℕ} (x guess : Bits (n + 1))
    (normal : (i : Fin (n + 1)) → Bool → Bits (m i)) (correction : (i : Fin (n + 1)) → Bits (m i)) :
    (Wire m → WireSeed n) ≃ (Wire m → WireSeed n) :=
  Equiv.piCongrRight fun w => MaskedLookup.uniformCoordinates (increments w x guess)
    (table (normal w.1 (x w.1) w.2) (correction w.1 w.2))

private theorem views_eq_render {m : Fin (n + 1) → ℕ} (x guess : Bits (n + 1))
    (normal : (i : Fin (n + 1)) → Bool → Bits (m i)) (correction : (i : Fin (n + 1)) → Bits (m i))
    (seeds : Wire m → WireSeed n) (w : Wire m) :
    views x guess normal correction seeds w =
      MaskedLookup.render (bit (switchSelected x guess normal correction w.1 w.2))
        (coordinates x guess normal correction seeds w) := by
  rw [← decode_views x guess normal correction seeds w, views, MaskedLookup.decode_view]
  exact MaskedLookup.view_eq_render _ _ _

private abbrev seedSize (m : Fin (n + 1) → ℕ) : ℕ :=
  (indexBits n * (n + 1) + modulus n * (n + 1)) * ∑ i, m i

private abbrev messageSize (m : Fin (n + 1) → ℕ) : ℕ :=
  (indexBits n + (modulus n + 1)) * ∑ i, m i

private noncomputable def unpackSeed (m : Fin (n + 1) → ℕ) :
    Bits (seedSize m) ≃ (Wire m → WireSeed n) := by
  classical
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_sigma, ZMod.card, ← pow_mul, ← pow_add]

private noncomputable def unpackMessage (m : Fin (n + 1) → ℕ) :
    Bits (messageSize m) ≃ (Wire m → WireMessage n) := by
  classical
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_sigma, ZMod.card]
  rw [show (2 ^ modulus n * 2) = 2 ^ (modulus n + 1) by rw [pow_succ]]
  simp only [← pow_add, ← pow_mul]

end PrivateSwitch

open PrivateSwitch in
/-- Realize the hidden-guess switch by a simultaneous protocol. Its full transcript has exact
privacy whenever the selected transcript has exact privacy. -/
theorem exists_switchProtocol {n outerBits : ℕ} (m : Fin (n + 1) → ℕ)
    (guess : Bits outerBits → Bits (n + 1))
    (normal : Bits outerBits → (i : Fin (n + 1)) → Bool → Bits (m i))
    (correction : Bits outerBits → (i : Fin (n + 1)) → Bits (m i))
    (decode : ((i : Fin (n + 1)) → Bits (m i)) → Bool) (f : Bits (n + 1) → Bool)
    (hc : ∀ x r, decode (switchSelected x (guess r) (normal r) (correction r)) = f x)
    (hp : ∀ x y, f x = f y → ∀ t,
      fiberCount (fun r => switchSelected x (guess r) (normal r) (correction r)) t =
      fiberCount (fun r => switchSelected y (guess r) (normal r) (correction r)) t) :
    ∃ q : Protocol (Fin (n + 1)), q.Correct f ∧ q.Private f ∧
      q.communication ≤ 4 * (n + 2) ^ 2 * (∑ i, m i) ∧
      q.seedBits ≤ outerBits + 4 * (n + 2) ^ 2 * (∑ i, m i) := by
  classical
  let seed : Bits (outerBits + seedSize m) ≃ Bits outerBits × (Wire m → WireSeed n) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, ← Fintype.card_congr (unpackSeed m)]
      simp [Bits, pow_add])
  let enc := (unpackMessage m).symm
  let q : Protocol (Fin (n + 1)) := {
    seedBits := outerBits + seedSize m
    messageBits := fun _ => messageSize m
    encode := fun i xi r => enc (outgoing i xi (guess (seed r).1) (normal (seed r).1)
      (correction (seed r).1) (seed r).2)
    decode := fun messages => decode (fun i j => bit.symm (MaskedLookup.decode
      (extract (fun k => unpackMessage m (messages k)) ⟨i, j⟩))) }
  let selected (x : Bits (n + 1)) (r : Bits outerBits) :=
    switchSelected x (guess r) (normal r) (correction r)
  let simulate (output : (i : Fin (n + 1)) → Bits (m i)) (u : Wire m → WireSeed n) :=
    fun i => enc (assemble (fun w => MaskedLookup.render (bit (output w.1 w.2)) (u w)) i)
  let e (x : Bits (n + 1)) := seed.trans (Equiv.prodCongrRight
    fun r => coordinates x (guess r) (normal r) (correction r))
  have htrans (x : Bits (n + 1)) (r : Bits q.seedBits) :
      q.transcript x r = fun i => enc (assemble
        (views x (guess (seed r).1) (normal (seed r).1) (correction (seed r).1) (seed r).2) i) := by
    funext i
    apply congrArg enc
    funext w
    exact outgoing_eq_assemble _ _ _ _ _ _ _
  have hsim (x : Bits (n + 1)) (r : Bits q.seedBits) :
      q.transcript x r = simulate (selected x (e x r).1) (e x r).2 := by
    rw [htrans]
    unfold simulate assemble
    simp only [views_eq_render, selected, e, Equiv.trans_apply, Equiv.prodCongrRight_apply_fst,
      Equiv.prodCongrRight_apply_snd]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro x r
    rw [htrans]
    change decode (fun i j => bit.symm (MaskedLookup.decode
      (extract (fun k => unpackMessage m (enc (assemble _ k))) ⟨i, j⟩))) = f x
    simp only [enc, Equiv.apply_symm_apply, extract_assemble, decode_views, Equiv.symm_apply_apply]
    exact hc x (seed r).1
  · intro x y hxy t
    obtain ⟨eOuter, hOuter⟩ := exists_equiv_of_fiberCount_eq (selected x) (selected y) (hp x y hxy)
    let e' := (e x).trans ((Equiv.prodCongr eOuter (Equiv.refl _)).trans (e y).symm)
    apply fiberCount_eq_of_equiv _ _ e' (fun r => ?_)
    rw [hsim, hsim]
    simp [e', hOuter]
  · have hLen : indexBits n + (modulus n + 1) ≤ 4 * (n + 2) := by
      have h₁ := Nat.log2_le_self (n + 1)
      have h₂ := modulus_le n
      unfold indexBits
      omega
    calc
      q.communication = ((n + 1) * (indexBits n + (modulus n + 1))) * ∑ i, m i := by
        simp [q, Protocol.communication, messageSize, Nat.mul_assoc]
      _ ≤ ((n + 2) * (4 * (n + 2))) * ∑ i, m i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hLen)
      _ = _ := by ring
  · have hLen : indexBits n + modulus n ≤ 4 * (n + 2) := by
      have h₁ := Nat.log2_le_self (n + 1)
      have h₂ := modulus_le n
      unfold indexBits
      omega
    change outerBits + seedSize m ≤ _
    apply Nat.add_le_add_left
    unfold seedSize
    rw [← Nat.add_mul]
    calc
      _ ≤ ((4 * (n + 2)) * (n + 2)) * ∑ i, m i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hLen (by omega))
      _ = _ := by ring

end PolynomialPSM
end

section
open scoped BigOperators
open PolynomialPSM.PrivateSwitch

namespace PolynomialPSM.ParallelLookup

def selected {n width outer : ℕ} (active : Fin width → Fin (n + 1) → Bool)
    (zero one : Bits outer → Bits width) (x : Bits (n + 1)) (r : Bits outer) : Bits width :=
  fun j => if ∀ i, active j i = true → x i = true then one r j else zero r j

private def localInput {n width : ℕ} (active : Fin width → Fin (n + 1) → Bool) (j : Fin width)
    (i : Fin (n + 1)) (b : Bool) : Bool := if active j i then b else true

private def increments {n width : ℕ} (active : Fin width → Fin (n + 1) → Bool)
    (x : Bits (n + 1)) (j : Fin width) : Fin (n + 1) → Index n :=
  fun i => mismatch (localInput active j i (x i)) true

private theorem increments_zero {n width : ℕ} (active : Fin width → Fin (n + 1) → Bool)
    (x : Bits (n + 1)) (j : Fin width) : (∑ i, increments active x j i) = 0 ↔
      ∀ i, active j i = true → x i = true := by
  rw [show (∑ i, increments active x j i) = (∑ i, mismatch (n := n) (localInput active j i (x i)) true) from rfl,
    sum_mismatch_eq_zero]
  constructor
  · intro h i hi
    simpa [localInput, hi] using congrFun h i
  · intro h
    funext i
    cases he : active j i <;> simp [localInput, he, h]

private noncomputable def table {n : ℕ} (zero one : Bool) (j : Index n) : ZMod 2 :=
  bit (if j = 0 then one else zero)

private abbrev maskLength (n width : ℕ) :=
  (indexBits n * (n + 1) + modulus n * (n + 1)) * width

private abbrev messageLength (n width : ℕ) := (indexBits n + (modulus n + 1)) * width

private noncomputable def maskPack (n width : ℕ) : Bits (maskLength n width) ≃ (Fin width → WireSeed n) := by
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod, ZMod.card,
    ← pow_mul, ← pow_add]

private noncomputable def messagePack (n width : ℕ) : Bits (messageLength n width) ≃ (Fin width → WireMessage n) := by
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod, ZMod.card]
  rw [show (2 ^ modulus n * 2) = 2 ^ (modulus n + 1) by rw [pow_succ]]
  simp only [← pow_add, ← pow_mul]

private theorem count_ignores_masks {α β τ : Type} [Fintype α] [Fintype β] (f : α → τ) (t : τ) :
    fiberCount (fun u : α × β => f u.1) t = Fintype.card β * fiberCount f t := by
  classical
  rw [Composition.fiberCount_kernel (fun a (_ : β) => f a)]
  have he (a : α) : fiberCount (fun _ : β => f a) t = if f a = t then Fintype.card β else 0 := by
    unfold fiberCount
    by_cases h : f a = t <;> simp [h]
  simp_rw [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fiberCount, Nat.mul_comm]
  congr 1

/-- A batch of shared tables can be evaluated simultaneously. Each selected bit is
controlled by a conjunction of chosen input bits. The extra masked transcript
is a common randomized map of the selected bits, so it adds no privacy loss. -/
theorem exists_parallelLookup {n width outer : ℕ} (active : Fin width → Fin (n + 1) → Bool)
    (zero one : Bits outer → Bits width) (decode : Bits width → Bool) (f : Bits (n + 1) → Bool) :
    ∃ extra : ℕ, ∃ q : Protocol (Fin (n + 1)),
      q.seedBits = outer + extra ∧
      q.communication ≤ 4 * (n + 2) ^ 2 * width ∧ extra ≤ 4 * (n + 2) ^ 2 * width ∧
      (∀ x, q.errorCount f x = 2 ^ extra *
        fiberCount (fun r => decide (decode (selected active zero one x r) ≠ f x)) true) ∧
      (∀ x y, q.distanceCount x y ≤ 2 ^ extra *
        lawDistance (selected active zero one x) (selected active zero one y)) := by
  classical
  let S := Fin width → WireSeed n
  let extra := maskLength n width
  have hCard : Fintype.card S = 2 ^ extra := by
    rw [← Fintype.card_congr (maskPack n width)]
    simp [Bits, extra]
  let seed : Bits (outer + extra) ≃ Bits outer × S := Fintype.equivOfCardEq (by
    simp [Fintype.card_prod, pow_add, Bits, hCard])
  let pack := messagePack n width
  let T (r : Bits outer) (j : Fin width) := table (n := n) (zero r j) (one r j)
  let views (x : Bits (n + 1)) (r : Bits outer × S) (j : Fin width) :=
    MaskedLookup.view (increments active x j) (T r.1 j) (r.2 j)
  let assemble (v : Fin width → WireView n) (i : Fin (n + 1)) :=
    pack.symm fun j => ((v j).1 i, (v j).2.1 i, (v j).2.2)
  let unpack (t : Fin (n + 1) → Bits (messageLength n width)) (j : Fin width) : WireView n :=
    (fun i => (pack (t i) j).1, fun i => (pack (t i) j).2.1, (pack (t 0) j).2.2)
  have hUnpack (v : Fin width → WireView n) (j : Fin width) : unpack (assemble v) j = v j := by
    simp [unpack, assemble]
  let q : Protocol (Fin (n + 1)) := {
    seedBits := outer + extra
    messageBits := fun _ => messageLength n width
    encode := fun i xi r => pack.symm fun j => MaskedLookup.message i
      (mismatch (localInput active j i xi) true) (T (seed r).1 j) ((seed r).2 j)
    decode := fun t => decode (fun j => bit.symm (MaskedLookup.decode (unpack t j))) }
  let P (x : Bits (n + 1)) := selected active zero one x
  have hView (x : Bits (n + 1)) (r : Bits q.seedBits) :
      q.transcript x r = assemble (views x (seed r)) := by
    funext i
    apply congrArg pack.symm
    funext j
    exact MaskedLookup.message_eq_view i (increments active x j) (T (seed r).1 j) ((seed r).2 j)
  have hSelect (x : Bits (n + 1)) (r : Bits outer × S) (j : Fin width) :
      (T r.1 j) (∑ i, increments active x j i) = bit (P x r.1 j) := by
    simp only [T, table, increments_zero, P, selected]
  have hDecode (x : Bits (n + 1)) (r : Bits q.seedBits) : q.decode (q.transcript x r) = decode (P x (seed r).1) := by
    rw [hView]
    change decode (fun j => bit.symm (MaskedLookup.decode (unpack (assemble (views x (seed r))) j))) = _
    simp only [hUnpack, views, MaskedLookup.decode_view, hSelect, Equiv.symm_apply_apply]
  let coordinates (x : Bits (n + 1)) (r : Bits outer) : S ≃ S :=
    Equiv.piCongrRight fun j => MaskedLookup.uniformCoordinates (increments active x j) (T r j)
  let e (x : Bits (n + 1)) := seed.trans (Equiv.prodCongrRight (coordinates x))
  let simulate (z : Bits width × S) := assemble (fun j => MaskedLookup.render (bit (z.1 j)) (z.2 j))
  have hSimulation (x : Bits (n + 1)) (r : Bits q.seedBits) :
      q.transcript x r = simulate (P x (e x r).1, (e x r).2) := by
    rw [hView]
    apply congrArg assemble
    funext j
    simp only [views, e, Equiv.trans_apply, Equiv.prodCongrRight_apply_fst,
      Equiv.prodCongrRight_apply_snd, coordinates]
    rw [← hSelect]
    exact MaskedLookup.view_eq_render _ _ _
  have hLen : indexBits n + (modulus n + 1) ≤ 4 * (n + 2) := by
    have h1 := Nat.log2_le_self (n + 1)
    have h2 := modulus_le n
    unfold indexBits
    omega
  refine ⟨extra, q, rfl, ?_, ?_, ?_, ?_⟩
  · calc
      q.communication = ((n + 1) * (indexBits n + (modulus n + 1))) * width := by
        simp [q, Protocol.communication, Nat.mul_assoc]
      _ ≤ ((n + 2) * (4 * (n + 2))) * width := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hLen)
      _ = _ := by ring
  · change (indexBits n * (n + 1) + modulus n * (n + 1)) * width ≤ _
    rw [← Nat.add_mul]
    calc
      _ ≤ ((4 * (n + 2)) * (n + 2)) * width :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  · intro x
    let bad (r : Bits outer) := decide (decode (P x r) ≠ f x)
    have hEq : q.errorCount f x = fiberCount (fun u : Bits outer × S => bad u.1) true :=
      fiberCount_eq_of_equiv _ _ seed (fun r => by rw [show q.decode (q.transcript x r) = _ from hDecode x r]) true
    rw [hEq, count_ignores_masks, hCard]
  · intro x y
    rw [← lawDistance_eq_protocol]
    let joint (x : Bits (n + 1)) (u : Bits outer × S) := (P x u.1, u.2)
    have hc (x : Bits (n + 1)) (t : (i : Fin (n + 1)) → Bits (q.messageBits i)) :
        fiberCount (q.transcript x) t = fiberCount (simulate ∘ joint x) t :=
      fiberCount_eq_of_equiv _ _ (e x) (hSimulation x) t
    unfold lawDistance
    simp_rw [hc]
    have h := Composition.lawDistance_map_le (joint x) (joint y) simulate
    rw [show lawDistance (joint x) (joint y) = Fintype.card S * lawDistance (P x) (P y) from
      Composition.lawDistance_addSeed (P x) (P y), hCard] at h
    exact h

end PolynomialPSM.ParallelLookup
end

section
open scoped BigOperators
open Finset PolynomialPSM.BooleanCube PolynomialPSM.TapeSampler PolynomialPSM.OneSidedExperiment
open PolynomialPSM.OneSidedBounds PolynomialPSM.TypicalSets PolynomialPSM.FiniteHashing

namespace PolynomialPSM.OneSidedProtocol

abbrev MonomialIndex (n : ℕ) := {s : Finset (Fin n) // s.card ≤ 2}

def tableBits (n : ℕ) : ℕ := Fintype.card (MonomialIndex n)

def viewBits (n r k d m : ℕ) : ℕ := d * (r * tableBits n) + (m * (d * k) + m)

def outerBits (n r k d m ℓ : ℕ) : ℕ := m * (d * k) + d * (r * tableBits n + (ℓ + (k - 2)))

private abbrev Coordinates (n r k d m : ℕ) :=
  (Fin d × Fin r × MonomialIndex n) ⊕ ((Fin m × Fin d × Fin k) ⊕ Fin m)

private noncomputable def wire (n r k d m : ℕ) : Fin (viewBits n r k d m) ≃ Coordinates n r k d m :=
  (Fintype.equivFinOfCardEq (by simp [Coordinates, Fintype.card_sum, Fintype.card_prod, viewBits, tableBits])).symm

private def field {n r k d m : ℕ} (v : View n r d k m) : Coordinates n r k d m → Bit
  | .inl (i, j, s) => v.2.1 i j s
  | .inr (.inl (a, i, j)) => v.1 a (i, j)
  | .inr (.inr a) => v.2.2 a

private noncomputable def fieldEquiv (n r k d m : ℕ) : View n r d k m ≃ (Coordinates n r k d m → Bit) where
  toFun := field
  invFun p := (fun a ij => p (.inr (.inl (a, ij.1, ij.2))),
    fun i j s => p (.inl (i, j, s)), fun a => p (.inr (.inr a)))
  left_inv := by rintro ⟨h, t, z⟩; rfl
  right_inv := by intro p; funext i; rcases i with (⟨a, b, c⟩ | ⟨a, b, c⟩ | a) <;> rfl

private noncomputable def pack (n r k d m : ℕ) : View n r d k m ≃ Bits (viewBits n r k d m) :=
  (fieldEquiv n r k d m).trans (Equiv.arrowCongr (wire n r k d m).symm PrivateSwitch.bit.symm)

private def involves {n r k d m : ℕ} (j : Coordinates n r k d m) (i : Fin n) : Bool :=
  match j with
  | .inl (_, _, s) => decide (i ∈ s.val)
  | .inr _ => false

private noncomputable def active {n r k d m : ℕ} (w : Fin (viewBits n r k d m)) : Fin n → Bool :=
  involves (wire n r k d m w)

private noncomputable def unshifted {n r k d m : ℕ} (hk : 2 ≤ k) (A : Answers n r)
    (s : Seeds n r k d m) : View n r d k m :=
  (s.1, (fun i => (s.2 i).1), hashStrings s.1 (fun i => emitted hk A (s.2 i)))

private theorem monomialShift_eq {n : ℕ} (x : Bits n) (s : MonomialIndex n) :
    monomialShift x s = if ∀ i ∈ s.val, x i = true then 1 else 0 := by
  classical
  unfold monomialShift
  by_cases hx : ∀ i ∈ s.val, x i = true
  · rw [if_pos hx]
    exact prod_eq_one (fun i hi => if_pos (hx i hi))
  · rw [if_neg hx]
    push Not at hx
    obtain ⟨i, hi, hx⟩ := hx
    exact prod_eq_zero hi (if_neg hx)

private theorem move_coordinate {n r : ℕ} {β : Type} (g : Bit → β) (x : Bits n)
    (server : ℕ) (u : Tape n r) (i : Fin r) (s : MonomialIndex n) :
    (if ∀ j ∈ s.val, x j = true then g (move (fun _ => true) server u i s) else g (u i s)) =
      g (move x server u i s) := by
  have hall : monomialShift (fun _ : Fin n => true) s = 1 := by simp [monomialShift]
  rw [move_apply, move_apply]
  by_cases hj : i.val = server
  · rw [if_pos hj, if_pos hj]
    change (if ∀ j ∈ s.val, x j = true then g (u i s + monomialShift (fun _ => true) s) else g (u i s)) =
      g (u i s + monomialShift x s)
    rw [hall]
    by_cases h : ∀ j ∈ s.val, x j = true
    · have hx := (monomialShift_eq x s).trans (if_pos h)
      rw [hx, if_pos h]
    · have hx := (monomialShift_eq x s).trans (if_neg h)
      rw [hx, if_neg h, add_zero]
  · rw [if_neg hj, if_neg hj, ite_self]

private theorem selected_revealed {n r k d m outer : ℕ} (hk : 2 ≤ k) (A : Answers (n + 1) r)
    (e : Bits outer ≃ Seeds (n + 1) r k d m) (x : Bits (n + 1)) (s : Bits outer) :
    ParallelLookup.selected active (fun r => pack (n + 1) _ _ _ _ (unshifted hk A (e r)))
      (fun r => pack (n + 1) _ _ _ _ (revealed hk A (fun _ => true) (e r))) x s =
        pack (n + 1) r k d m (revealed hk A x (e s)) := by
  classical
  funext w
  let u := e s
  let j := wire (n + 1) r k d m w
  change (if ∀ i, active w i = true → x i = true then
    PrivateSwitch.bit.symm (field (revealed hk A (fun _ => true) u) j) else
      PrivateSwitch.bit.symm (field (unshifted hk A u) j)) = PrivateSwitch.bit.symm (field (revealed hk A x u) j)
  change (if ∀ i, involves j i = true → x i = true then _ else _) = _
  cases j with
  | inl p =>
    obtain ⟨i, b, t⟩ := p
    simp only [field, involves, revealed, Experiment.hashed, repeated, sample, unshifted, decide_eq_true_eq]
    exact move_coordinate PrivateSwitch.bit.symm x (u.2 i).2.1.val (u.2 i).1 b t
  | inr p =>
    cases p <;> simp [field, involves, revealed, Experiment.hashed, repeated, sample]

theorem seeds_card {n r k d m ℓ : ℕ} (hk : k = 2 ^ ℓ) :
    Fintype.card (Seeds n r k d m) = 2 ^ outerBits n r k d m ℓ := by
  classical
  simp only [Seeds, Keys, BinaryMatrix, Seed, ServerSeed, Tape, QuadraticTable, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card, outerBits, tableBits]
  simp only [hk, ← pow_mul, ← pow_add]
  congr 1
  ac_rfl

private theorem scale_count (a S precision : ℕ) (hS : 0 < S) (h : (a : ℝ) / S ≤ inversePower precision) :
    2 ^ precision * a ≤ S := by
  rw [inversePower_nat, div_le_div_iff₀ (by exact_mod_cast hS) (by positivity), one_mul, mul_comm] at h
  exact_mod_cast h

private theorem scale_epsilon (precision : ℕ) (a : ℝ) (ha : a ≤ 16) :
    a * inversePower (precision + 4 : ℕ) ≤ inversePower precision := by
  push_cast
  have h4 : inversePower (4 : ℝ) = 1 / 16 := by
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ 4 = 16 by norm_num] at ⊢
    simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 4 = 16 by norm_num] using inversePower_nat 4
  rw [inversePower_add, h4]
  have h := mul_le_mul_of_nonneg_right ha (inversePower_pos (precision : ℝ)).le
  norm_num
  linarith

/-- The hashed experiment is realized by simultaneous fair-bit messages with the
same error and within-class privacy bounds. The only input-dependent revealed
coordinates are quadratic monomials of the original player bits. -/
theorem exists_realized {n r k d m ℓ : ℕ} (hpow : k = 2 ^ ℓ) (hk : 2 ≤ k) (A : Answers (n + 1) r)
    (f : Bits (n + 1) → Bool) (decode : View (n + 1) r d k m → Bool) (precision : ℕ)
    (he : ∀ x, Experiment.law (fun s => decide (decode (revealed hk A x s) ≠ f x)) true ≤
      4 * inversePower (precision + 4 : ℕ))
    (hp : ∀ x y, f x = false → f y = false →
      (lawDistance (revealed (d := d) (m := m) hk A x) (revealed hk A y) : ℝ) /
        Fintype.card (Seeds (n + 1) r k d m) ≤
        6 * inversePower (precision + 4 : ℕ)) :
    ∃ q : Protocol (Fin (n + 1)),
      (∀ x, 2 ^ precision * q.errorCount f x ≤ 2 ^ q.seedBits) ∧
      (∀ x y, f x = false → f y = false → 2 ^ precision * q.distanceCount x y ≤ 2 ^ q.seedBits) ∧
      q.communication ≤ 4 * (n + 2) ^ 2 * viewBits (n + 1) r k d m ∧
      q.seedBits ≤ outerBits (n + 1) r k d m ℓ + 4 * (n + 2) ^ 2 * viewBits (n + 1) r k d m := by
  classical
  let S := Seeds (n + 1) r k d m
  let o := outerBits (n + 1) r k d m ℓ
  let w := viewBits (n + 1) r k d m
  have hCard : Fintype.card S = 2 ^ o := seeds_card hpow
  let e : Bits o ≃ S := Fintype.equivOfCardEq (by simp [Bits, hCard])
  let pack := pack (n + 1) r k d m
  let zero (s : Bits o) : Bits w := pack (unshifted hk A (e s))
  let one (s : Bits o) : Bits w := pack (revealed hk A (fun _ => true) (e s))
  let selected (x : Bits (n + 1)) := ParallelLookup.selected active zero one x
  let decodePacked (v : Bits w) := decode (pack.symm v)
  have hEq (x : Bits (n + 1)) (s : Bits o) : selected x s = pack (revealed hk A x (e s)) :=
    selected_revealed hk A e x s
  obtain ⟨extra, q, hSeed, hComm, hExtra, hError, hPriv⟩ :=
    ParallelLookup.exists_parallelLookup active zero one decodePacked f
  refine ⟨q, ?_, ?_, hComm, ?_⟩
  · intro x
    let bad (s : S) := decide (decode (revealed hk A x s) ≠ f x)
    have hCount : fiberCount (fun s => decide (decodePacked (selected x s) ≠ f x)) true = fiberCount bad true :=
      fiberCount_eq_of_equiv _ _ e (fun s => by simp only [hEq, decodePacked, Equiv.symm_apply_apply, bad]) true
    have hQuality := (he x).trans (scale_epsilon precision 4 (by norm_num))
    have hScaled := scale_count (fiberCount bad true) (Fintype.card S) precision (by rw [hCard]; positivity) hQuality
    rw [hCard] at hScaled
    rw [hError, hCount, hSeed, pow_add, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hScaled |>.trans_eq (Nat.mul_comm _ _)
  · intro x y hx hy
    let rx : S → View (n + 1) r d k m := revealed hk A x
    let ry : S → View (n + 1) r d k m := revealed hk A y
    have hsame (x : Bits (n + 1)) (z : Bits w) : fiberCount (selected x) z =
        fiberCount (pack ∘ revealed hk A x) z := fiberCount_eq_of_equiv _ _ e (hEq x) z
    have hDist : lawDistance (selected x) (selected y) ≤ lawDistance rx ry := by
      have h := Composition.lawDistance_map_le rx ry pack
      unfold lawDistance at h ⊢
      simp_rw [hsame]
      exact h
    have hQual := (hp x y hx hy).trans (scale_epsilon precision 6 (by norm_num))
    have hScale := scale_count (lawDistance rx ry) (Fintype.card S) precision (by rw [hCard]; positivity) hQual
    rw [hCard] at hScale
    rw [hSeed, pow_add]
    calc
      _ ≤ 2 ^ precision * (2 ^ extra * lawDistance (selected x) (selected y)) := Nat.mul_le_mul_left _ (hPriv x y)
      _ ≤ 2 ^ precision * (2 ^ extra * lawDistance rx ry) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDist)
      _ = 2 ^ extra * (2 ^ precision * lawDistance rx ry) := by rw [Nat.mul_left_comm]
      _ ≤ _ := by rw [Nat.mul_comm (2 ^ o)]; exact Nat.mul_le_mul_left _ hScale
  · rw [hSeed]
    exact Nat.add_le_add_left hExtra o

end PolynomialPSM.OneSidedProtocol
end

section
open scoped BigOperators
open Finset PolynomialPSM.OneSidedBounds PolynomialPSM.OneSidedProtocol

namespace PolynomialPSM
namespace OneSided

def degreeBound (C : ℕ) : ℕ := (6 * (2 * (C + 1)) + 8) * 52

private theorem tableBits_le (n : ℕ) : tableBits n ≤ 1 + n + n ^ 2 := by
  classical
  unfold tableBits
  rw [Fintype.card_subtype]
  let U : Finset (Fin n) := univ
  have hsub : (univ.filter (fun s : Finset (Fin n) => s.card ≤ 2)) ⊆
      ((U.powersetCard 0 ∪ U.powersetCard 1) ∪ U.powersetCard 2) := by
    intro s hs
    have h := (mem_filter.mp hs).2
    have h' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    simpa [U, mem_powersetCard, subset_univ, or_assoc] using h'
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ (U.powersetCard 0).card + (U.powersetCard 1).card + (U.powersetCard 2).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ 1 + n + n ^ 2 := by
      simp only [card_powersetCard, U, card_univ, Fintype.card_fin, Nat.choose_zero_right, Nat.choose_one_right]
      exact Nat.add_le_add_left (Nat.choose_le_pow n 2) _

private theorem add_power_bound {B a b i j : ℕ} (hB : 2 ≤ B) (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) :
    a + b ≤ B ^ (max i j + 1) := by
  have hB' : 0 < B := by omega
  have ha' := ha.trans (Nat.pow_le_pow_right hB' (le_max_left i j))
  have hb' := hb.trans (Nat.pow_le_pow_right hB' (le_max_right i j))
  calc
    _ ≤ B ^ max i j + B ^ max i j := Nat.add_le_add ha' hb'
    _ = B ^ max i j * 2 := by omega
    _ ≤ B ^ max i j * B := Nat.mul_le_mul_left _ hB
    _ = _ := (pow_succ _ _).symm

private theorem mul_power_bound {B a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) :
    a * b ≤ B ^ (i + j) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

private theorem resources_of_base (n precision r k ℓ m M : ℕ) (hM : 2 ≤ M)
    (hN : n ≤ M) (hP : precision ≤ M) (hR : r ≤ M) (hK : k ≤ M) (hL : ℓ ≤ M)
    (hQ : tableBits n ≤ M) (hG : gapScale k ≤ M) (hI : informationBound k ≤ M)
    (hm : m ≤ repetitions n precision k * (informationBound k + 1) + n + precision + 5) :
    let d := repetitions n precision k
    outerBits n r k d m ℓ + 4 * (n + 1) ^ 2 * viewBits n r k d m ≤ M ^ 52 := by
  let d := repetitions n precision k
  have hMp : 0 < M := by omega
  have hOne : 1 ≤ M ^ 1 := Nat.one_le_pow _ _ hMp
  have h512 : 512 ≤ M ^ 9 := Nat.pow_le_pow_left hM 9
  have hMn : n ≤ M ^ 1 := by simpa only [pow_one] using hN
  have hMp1 : precision ≤ M ^ 1 := by simpa only [pow_one] using hP
  have hW : n + 3 * (precision + 4) + 3 ≤ M ^ 5 := by
    have h16 : 16 ≤ M ^ 4 := Nat.pow_le_pow_left hM 4
    calc
      _ ≤ 16 * M := by omega
      _ ≤ M ^ 4 * M := Nat.mul_le_mul_right _ h16
      _ = _ := (pow_succ _ _).symm
  have hRep : d ≤ M ^ 18 := by
    have hi2 : informationBound k ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hI 2
    have hg2 : gapScale k ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hG 2
    unfold d repetitions
    calc
      _ ≤ M ^ 9 * M ^ 2 * M ^ 2 * M ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h512 hi2) hg2) hW
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  have hm' : m ≤ M ^ 22 := by
    have hi : informationBound k ≤ M ^ 1 := by simpa only [pow_one] using hI
    have hi1 : informationBound k + 1 ≤ M ^ 2 := add_power_bound hM hi hOne
    have hprod := mul_power_bound hRep hi1
    have hsmall : n + precision + 5 ≤ M ^ 4 := by
      have h5 : 5 ≤ M ^ 3 := (show 5 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_left hM 3)
      exact add_power_bound hM (add_power_bound hM hMn hMp1) h5
    have hmain : d * (informationBound k + 1) + (n + precision + 5) ≤ M ^ 21 :=
      add_power_bound hM hprod hsmall
    have hh : d * (informationBound k + 1) + n + precision + 5 ≤ M ^ 21 := by
      simpa only [Nat.add_assoc] using hmain
    exact hm.trans (hh.trans (Nat.pow_le_pow_right hMp (by decide : 21 ≤ 22)))
  have hQ1 : tableBits n ≤ M ^ 1 := by simpa only [pow_one] using hQ
  have hr1 : r ≤ M ^ 1 := by simpa only [pow_one] using hR
  have hk1 : k ≤ M ^ 1 := by simpa only [pow_one] using hK
  have hℓ1 : ℓ ≤ M ^ 1 := by simpa only [pow_one] using hL
  have hk2 : k - 2 ≤ M ^ 1 := (Nat.sub_le ..).trans hk1
  have hKeys : m * (d * k) ≤ M ^ 41 := mul_power_bound hm' (mul_power_bound hRep hk1)
  have hTape : r * tableBits n ≤ M ^ 2 := mul_power_bound hr1 hQ1
  have hView : viewBits n r k d m ≤ M ^ 43 := by
    have ht : d * (r * tableBits n) ≤ M ^ 20 := mul_power_bound hRep hTape
    have hs : m * (d * k) + m ≤ M ^ 42 := add_power_bound hM hKeys hm'
    unfold viewBits
    exact add_power_bound hM ht hs
  have hOuter : outerBits n r k d m ℓ ≤ M ^ 42 := by
    have ht : ℓ + (k - 2) ≤ M ^ 2 := add_power_bound hM hℓ1 hk2
    have hs : r * tableBits n + (ℓ + (k - 2)) ≤ M ^ 3 := add_power_bound hM hTape ht
    have hAll : d * (r * tableBits n + (ℓ + (k - 2))) ≤ M ^ 21 := mul_power_bound hRep hs
    unfold outerBits
    exact add_power_bound hM hKeys hAll
  have hUp : n + 1 ≤ M ^ 2 := add_power_bound hM hMn hOne
  have hF : 4 * (n + 1) ^ 2 ≤ M ^ 6 := by
    have h4 : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
    have hsq : (n + 1) ^ 2 ≤ M ^ 4 := by
      change (n + 1) ^ 2 ≤ M ^ (2 * 2)
      rw [pow_mul]
      exact Nat.pow_le_pow_left hUp 2
    exact mul_power_bound h4 hsq
  have hAll : outerBits n r k d m ℓ + 4 * (n + 1) ^ 2 * viewBits n r k d m ≤ M ^ 50 :=
    add_power_bound hM hOuter (mul_power_bound hF hView)
  exact hAll.trans (Nat.pow_le_pow_right hMp (by decide : 50 ≤ 52))

private theorem resources (C n precision r k ℓ m : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hrBound : r ≤ C * (n.log2 + 1)) (hk : k = 2 ^ ℓ) (hℓ : ℓ = r.log2 + 1)
    (hm : m ≤ repetitions n precision k * (informationBound k + 1) + n + precision + 5) :
    let d := repetitions n precision k
    outerBits n r k d m ℓ + 4 * (n + 1) ^ 2 * viewBits n r k d m ≤
      (n + precision + 1) ^ degreeBound C := by
  let B := n + precision + 1
  let κ := 2 * (C + 1)
  let D := 6 * κ + 8
  let M := B ^ D
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hBp : 0 < B := by omega
  have hklog : k ≤ κ * (n.log2 + 1) := by
    have h1 : k ≤ 2 * r := by
      rw [hk, hℓ, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hr.ne')
    have h2 : 2 * r ≤ 2 * (C * (n.log2 + 1)) := Nat.mul_le_mul_left _ hrBound
    refine h1.trans (h2.trans ?_)
    dsimp [κ]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hkExp : 2 ^ k ≤ B ^ (2 * κ) := by
    calc
      _ ≤ 2 ^ (κ * (n.log2 + 1)) := Nat.pow_le_pow_right (by decide) hklog
      _ = 2 ^ κ * (2 ^ n.log2) ^ κ := by
        rw [Nat.mul_comm κ, pow_mul, pow_succ', mul_pow]
      _ ≤ B ^ κ * B ^ κ := Nat.mul_le_mul (Nat.pow_le_pow_left hB _)
        (Nat.pow_le_pow_left ((Nat.log2_self_le hn.ne').trans (by dsimp [B]; omega)) _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hrk : r < k := by rw [hk, hℓ]; exact Nat.lt_log2_self
  have hkp : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hM : 2 ≤ M := hB.trans (by simpa using Nat.pow_le_pow_right hBp (show 1 ≤ D by dsimp [D]; omega))
  have hBM : B ≤ M := by simpa using Nat.pow_le_pow_right hBp (show 1 ≤ D by dsimp [D]; omega)
  have hSmall (a : ℕ) (h : a ≤ 2 ^ k) : a ≤ M :=
    h.trans (hkExp.trans (Nat.pow_le_pow_right hBp (by dsimp [D]; omega)))
  have hN : n ≤ M := (by dsimp [B]; omega : n ≤ B).trans hBM
  have hP : precision ≤ M := (by dsimp [B]; omega : precision ≤ B).trans hBM
  have hR : r ≤ M := hSmall r (hrk.le.trans hkp)
  have hK : k ≤ M := hSmall k hkp
  have hL : ℓ ≤ M := by
    rw [hℓ]
    have h : r.log2 + 1 ≤ k := (Nat.succ_le_succ (Nat.log2_le_self r)).trans hrk
    exact h.trans hK
  have hQ : tableBits n ≤ M := by
    refine (tableBits_le n).trans ?_
    have hB2 : n ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by dsimp [B]; omega) _
    have hOne : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hBp
    have hN2 : n ≤ B ^ 2 := (by dsimp [B]; omega : n ≤ B).trans (by simpa using Nat.pow_le_pow_right hBp (by decide : 1 ≤ 2))
    have ht₁ := add_power_bound hB hOne hN2
    have ht₂ := add_power_bound hB ht₁ hB2
    exact ht₂.trans (Nat.pow_le_pow_right hBp (by dsimp [D]; omega))
  have hkPlus : k + 1 ≤ B ^ (2 * κ + 1) := by
    have hk0 := hkp.trans hkExp
    have hOne : 1 ≤ B ^ (2 * κ) := Nat.one_le_pow _ _ hBp
    simpa only [max_self] using add_power_bound hB hk0 hOne
  have hG : gapScale k ≤ M := by
    have hsq := Nat.pow_le_pow_left hkPlus 2
    rw [← pow_mul] at hsq
    exact (mul_power_bound hsq hkExp).trans (Nat.pow_le_pow_right hBp (by dsimp [D]; omega))
  have hI : informationBound k ≤ M := by
    have h4 : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
    have hsq := Nat.pow_le_pow_left hkPlus 2
    rw [← pow_mul] at hsq
    exact (mul_power_bound h4 hsq).trans (Nat.pow_le_pow_right hBp (by dsimp [D]; omega))
  have hmain := resources_of_base n precision r k ℓ m M hM hN hP hR hK hL hQ hG hI hm
  change let d := repetitions n precision k
    outerBits n r k d m ℓ + 4 * (n + 1) ^ 2 * viewBits n r k d m ≤ B ^ (D * 52)
  rw [pow_mul]
  exact hmain

end OneSided

open OneSided in
/-- Polynomial-resource one-sided PSM at every inverse-power-of-two precision, from
quadratic XOR reconstruction and the entropy gap. -/
theorem oneSidedAt {C : ℕ} (h : QuadraticAt C) (gap : EntropyGap) :
    OneSidedAt 1 (degreeBound C) := by
  intro n precision f
  cases n with
  | zero =>
    let p : Protocol (Fin 0) := {
      seedBits := 0
      messageBits := fun _ => 0
      encode := fun i => Fin.elim0 i
      decode := fun _ => f (fun _ => false) }
    refine ⟨p, ?_, ?_, ?_, Nat.zero_le _⟩
    · intro x
      have he : p.errorCount f x = 0 := by
        unfold Protocol.errorCount
        apply (fiberCount_eq_zero_iff _ _).2
        intro r
        change decide (f (fun _ => false) ≠ f x) ≠ true
        rw [show (fun _ : Fin 0 => false) = x from Subsingleton.elim _ _]
        simp
      rw [he, Nat.mul_zero]
      exact Nat.zero_le _
    · intro x y _ _
      rw [show x = y from Subsingleton.elim _ _]
      simp [Protocol.distanceCount]
    · simp [p, Protocol.communication]
  | succ n =>
    obtain ⟨r, shifted, last, hr, hrc, hrec⟩ := h (n + 1) (by omega) f
    let ℓ := r.log2 + 1
    let k := 2 ^ ℓ
    have hkr : r < k := Nat.lt_log2_self
    have hk : 2 ≤ k := by omega
    let A : TapeSampler.Answers (n + 1) r := ⟨shifted, last⟩
    obtain ⟨m, hm, decode, he, hp⟩ := OneSidedExperiment.exists_revealed_test A hkr hk f hrec gap precision
    obtain ⟨q, hqe, hqp, hComm, hSeed⟩ := exists_realized (ℓ := ℓ) rfl hk A f decode precision he hp
    have hBound := resources C (n + 1) precision r k ℓ m (by omega) hr hrc rfl rfl hm
    have hsize : q.communication ≤ (n + 1 + precision + 1) ^ degreeBound C :=
      hComm.trans ((Nat.le_add_left _ _).trans hBound)
    exact ⟨q, hqe, hqp, by simpa only [one_mul] using hsize, by simpa only [one_mul] using hSeed.trans hBound⟩

end PolynomialPSM
end

section
open scoped BigOperators
open Finset PolynomialPSM.BooleanCube

namespace PolynomialPSM.QuadraticPIR

abbrev Table (ι : Type) := {s : Finset ι // s.card ≤ 2} → Bit

def shift {ι : Type} (x : Cube ι) : Table ι := fun s => monomial s.val x

def Step (ι : Type) [Fintype ι] (d : ℕ) : Prop :=
  ∃ answer : Table ι → Bit, ∀ t : Table ι,
    (fun x => answer (t + shift x) + monomial univ x) ∈ degree ι d

def nextDegree (d : ℕ) : ℕ := d - max 1 (d / 8)

theorem nextDegree_mono : Monotone nextDegree := by
  intro a b hab
  unfold nextDegree
  omega

def HasSteps : Prop := ∀ (ι : Type) [Fintype ι], Step ι (nextDegree (Fintype.card ι))

section Finite

variable {ι : Type} [Fintype ι]

def restrictTable (s : Finset ι) (t : Table ι) : Table s :=
  fun p => t ⟨p.val.map ⟨Subtype.val, Subtype.val_injective⟩, by simpa using p.property⟩

omit [Fintype ι] in
theorem restrict_shift (s : Finset ι) (t : Table ι) (x : Cube ι) :
    restrictTable s (t + shift x) = restrictTable s t + shift (fun i : s => x i) := by
  funext p
  simp [restrictTable, shift, monomial]

private def lift (s : Finset ι) : CubeFn s →ₗ[Bit] CubeFn ι where
  toFun g x := g (fun i : s => x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
private theorem lift_monomial (s : Finset ι) (p : Finset s) :
    lift s (monomial p) = monomial (p.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  funext x
  simp [lift, monomial]

omit [Fintype ι] in
private theorem lift_mem (s : Finset ι) {g : CubeFn s} {d : ℕ} (hg : g ∈ degree s d) :
    lift s g ∈ degree ι d := by
  have h : degree s d ≤ (degree ι d).comap (lift s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    change lift s (monomial p.val) ∈ degree ι d
    rw [lift_monomial]
    exact monomial_mem _ (by simpa using p.property)
  exact h hg

omit [Fintype ι] in
private theorem sum_monomial_lift (s : Finset ι) :
    lift s (monomial (univ : Finset s)) = monomial s := by
  classical
  rw [lift_monomial]
  congr 1
  ext i
  simp

/-- A degree step applied separately to each monomial of the current database function. -/
structure Lowering (d e : ℕ) where
  answer : degree ι d → Table ι → Bit
  residual : degree ι d → Table ι → degree ι e
  correct : ∀ (g : degree ι d) (t : Table ι) (x : Cube ι),
    (residual g t : CubeFn ι) x + answer g (t + shift x) = (g : CubeFn ι) x

private noncomputable def lower (steps : HasSteps) (d : ℕ) : Lowering (ι := ι) d (nextDegree d) := by
  classical
  let coeff (g : degree ι d) := Classical.choose (exists_coefficients g.property)
  let localAnswer (s : {s : Finset ι // s.card ≤ d}) := Classical.choose (steps s.val)
  have localSpec (s : {s : Finset ι // s.card ≤ d}) (t : Table s.val) :
      (fun x => localAnswer s (t + shift x) + monomial univ x) ∈
        degree s.val (nextDegree (Fintype.card s.val)) := Classical.choose_spec (steps s.val) t
  let response (g : degree ι d) (t : Table ι) : Bit :=
    ∑ s, coeff g s * localAnswer s (restrictTable s.val t)
  let rest (g : degree ι d) (t : Table ι) : CubeFn ι :=
    ∑ s, coeff g s • lift s.val (fun x => localAnswer s (restrictTable s.val t + shift x) + monomial univ x)
  have hrest (g : degree ι d) (t : Table ι) : rest g t ∈ degree ι (nextDegree d) := by
    apply Submodule.sum_mem
    intro s _
    apply Submodule.smul_mem
    have h : Fintype.card s.val ≤ d := by simpa using s.property
    exact degree_mono (nextDegree_mono h) (lift_mem s.val (localSpec s (restrictTable s.val t)))
  refine ⟨response, fun g t => ⟨rest g t, hrest g t⟩, ?_⟩
  intro g t x
  rw [← congrFun (Classical.choose_spec (exists_coefficients g.property)) x]
  simp only [rest, response, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have hm : monomial (univ : Finset s.val) (fun i : s.val => x i) = monomial s.val x :=
    congrFun (sum_monomial_lift s.val) x
  change coeff g s * (localAnswer s (restrictTable s.val t + shift (fun i : s.val => x i)) +
    monomial (univ : Finset s.val) (fun i : s.val => x i)) +
    coeff g s * localAnswer s (restrictTable s.val (t + shift x)) = coeff g s * monomial s.val x
  rw [hm, restrict_shift]
  generalize coeff g s = c
  generalize localAnswer s (restrictTable s.val t + shift (fun i : s.val => x i)) = a
  generalize monomial s.val x = b
  rw [show c * (a + b) + c * a = (c * a + c * a) + c * b by ring, ZModModule.add_self, zero_add]

def degreeAfter : ℕ → ℕ → ℕ
  | 0, d => d
  | r + 1, d => degreeAfter r (nextDegree d)

def shiftAt {r : ℕ} (x : Cube ι) (j : Fin r) (tape : Fin r → Table ι) : Fin r → Table ι :=
  fun i => if i = j then tape i + shift x else tape i

private noncomputable def residual (steps : HasSteps) :
    (r d : ℕ) → degree ι d → (Fin r → Table ι) → degree ι (degreeAfter r d)
  | 0, _, g, _ => g
  | r + 1, d, g, tape => residual steps r (nextDegree d) ((lower steps d).residual g (tape 0)) (tape ·.succ)

private noncomputable def answer (steps : HasSteps) :
    (r d : ℕ) → degree ι d → Fin r → (Fin r → Table ι) → Bit
  | 0, _, _, i, _ => Fin.elim0 i
  | r + 1, d, g, i, tape =>
    Fin.cases ((lower steps d).answer g (tape 0))
      (fun j => answer steps r (nextDegree d) ((lower steps d).residual g (tape 0)) j (tape ·.succ)) i

private theorem reconstruct (steps : HasSteps) (r d : ℕ) (g : degree ι d) (tape : Fin r → Table ι)
    (x : Cube ι) :
    (∑ j, answer steps r d g j (shiftAt x j tape)) + (residual steps r d g tape : CubeFn ι) x =
      (g : CubeFn ι) x := by
  induction r generalizing d with
  | zero => simp [residual]
  | succ r ih =>
    let g' := (lower steps d).residual g (tape 0)
    have htail (j : Fin r) :
        answer steps (r + 1) d g j.succ (shiftAt x j.succ tape) =
          answer steps r (nextDegree d) g' j (shiftAt x j (tape ·.succ)) := by
      have heq : (shiftAt x j.succ tape) 0 = tape 0 := by simp [shiftAt, (Fin.succ_ne_zero j).symm]
      have hrest : (fun i : Fin r => shiftAt x j.succ tape i.succ) = shiftAt x j (tape ·.succ) := by
        funext i
        simp [shiftAt]
      simp only [answer, Fin.cases_succ, heq, hrest, g']
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl (fun j _ => htail j), add_assoc]
    change (lower steps d).answer g (tape 0 + shift x) +
      ((∑ j, answer steps r (nextDegree d) g' j (shiftAt x j (tape ·.succ))) +
        (residual steps r (nextDegree d) g' (tape ·.succ) : CubeFn ι) x) = _
    rw [ih (nextDegree d) g' (tape ·.succ), add_comm]
    exact (lower steps d).correct g (tape 0) x

private theorem degree_zero_constant {g : CubeFn ι} (hg : g ∈ degree ι 0) (x y : Cube ι) : g x = g y := by
  obtain ⟨c, rfl⟩ := exists_coefficients hg
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply sum_congr rfl
  intro s _
  have he : s.val = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero s.property)
  rw [he]
  simp [monomial]

end Finite

private theorem nextDegree_bound (d : ℕ) : 16 * nextDegree d ≤ 15 * d := by
  unfold nextDegree
  omega

private theorem geometric_bound (r d : ℕ) :
    (degreeAfter r d : ℚ) ≤ (15 / 16 : ℚ) ^ r * d := by
  induction r generalizing d with
  | zero => simp [degreeAfter]
  | succ r ih =>
    have h : (16 : ℚ) * (nextDegree d : ℚ) ≤ 15 * (d : ℚ) := by exact_mod_cast nextDegree_bound d
    calc
      _ ≤ (15 / 16 : ℚ) ^ r * nextDegree d := ih (nextDegree d)
      _ ≤ (15 / 16 : ℚ) ^ r * ((15 / 16 : ℚ) * d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]

private theorem reaches_zero (n : ℕ) : degreeAfter (16 * (n.log2 + 1)) n = 0 := by
  let l := n.log2 + 1
  have hb : ((15 / 16 : ℚ) ^ 16) ≤ 1 / 2 := by norm_num
  have hn : (n : ℚ) < (2 : ℚ) ^ l := by exact_mod_cast (Nat.lt_log2_self (n := n))
  have h : (degreeAfter (16 * l) n : ℚ) < 1 := by
    calc
      _ ≤ (15 / 16 : ℚ) ^ (16 * l) * n := geometric_bound _ _
      _ ≤ (1 / 2 : ℚ) ^ l * n := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (Nat.cast_nonneg _)
      _ < (1 / 2 : ℚ) ^ l * (2 : ℚ) ^ l := mul_lt_mul_of_pos_left hn (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  exact Nat.lt_one_iff.mp (by exact_mod_cast h)

private def boolOfBit (b : Bit) : Bool := decide (b = 1)

private def bitOfBool (b : Bool) : Bit := if b then 1 else 0

private theorem boolOfBit_ofBool (b : Bool) : boolOfBit (bitOfBool b) = b := by
  cases b <;> decide

/-- Iterating the one-sided degree step gives logarithmically many quadratic shifts
with one XOR reply per shift, as in Ragavan's Theorem 7.17. -/
theorem quadraticXorPIR_of_steps (steps : HasSteps) : QuadraticAt 16 := by
  intro n _ f
  let r := 16 * (n.log2 + 1)
  let g : degree (Fin n) n := ⟨fun x => bitOfBool (f (fun i => boolOfBit (x i))), by
    simpa using degree_card (fun x => bitOfBool (f (fun i => boolOfBit (x i))))⟩
  refine ⟨r, answer steps r n g, fun t => (residual steps r n g t : CubeFn (Fin n)) 0, by dsimp [r]; omega,
    le_rfl, ?_⟩
  intro x tape
  let bx : Cube (Fin n) := fun i => bitOfBool (x i)
  have hs (j : Fin r) : shiftBlock x j tape = shiftAt bx j tape := rfl
  simp only [hs]
  have hdeg : degreeAfter r n = 0 := reaches_zero n
  have hres : (residual steps r n g tape : CubeFn (Fin n)) ∈ degree (Fin n) 0 :=
    hdeg ▸ (residual steps r n g tape).property
  rw [degree_zero_constant hres 0 bx, reconstruct steps r n g tape bx]
  change bitOfBool (f (fun i => boolOfBit (bitOfBool (x i)))) = _
  rw [show (fun i => boolOfBit (bitOfBool (x i))) = x from funext fun i => boolOfBit_ofBool (x i)]
  rfl

end PolynomialPSM.QuadraticPIR

open scoped BigOperators
open Finset PolynomialPSM.BooleanCube

namespace PolynomialPSM.CentreMatrices

abbrev MatrixFamily (rows centre : Type) (h : ℕ) := rows → Fin h → centre → Bit

noncomputable def weight {ι : Type} [Fintype ι] (x : Cube ι) : ℕ :=
  (univ.filter fun i => x i = 1).card

/-- A coefficient at `p` contributes equally to its own column and the root column.
This makes every row odd, including the row of the zero parameter. -/
def evaluate {rows centre : Type} [Fintype centre] {h : ℕ} (root : centre)
    (a : MatrixFamily rows centre h) (v : Cube (Fin h)) (x : Cube centre) : Cube rows :=
  fun q => x root + ∑ l, ∑ p, (v l * (x p + x root)) * a q l p

@[simp] theorem evaluate_zero {rows centre : Type} [Fintype centre] {h : ℕ} (root : centre)
    (a : MatrixFamily rows centre h) (x : Cube centre) : evaluate root a 0 x = fun _ => x root := by
  funext q; simp [evaluate]

@[simp] theorem evaluate_one {rows centre : Type} [Fintype centre] {h : ℕ} (root : centre)
    (a : MatrixFamily rows centre h) (v : Cube (Fin h)) : evaluate root a v 1 = 1 := by
  funext q; simp [evaluate, ZModModule.add_self]

theorem evaluate_add {rows centre : Type} [Fintype centre] {h : ℕ} (root : centre)
    (a : MatrixFamily rows centre h) (v : Cube (Fin h)) (x y : Cube centre) :
    evaluate root a v (x + y) = evaluate root a v x + evaluate root a v y := by
  funext q
  simp only [evaluate, Pi.add_apply]
  rw [add_add_add_comm (x root), ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

private theorem sum_weight {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∑ x : Cube ι, (1 / 4 : ℚ) ^ weight x) = (5 / 4 : ℚ) ^ Fintype.card ι := by
  classical
  let a (b : Bit) : ℚ := if b = 1 then 1 / 4 else 1
  have hp (x : Cube ι) : (1 / 4 : ℚ) ^ weight x = ∏ i, a (x i) := by
    unfold a weight
    rw [← prod_filter, prod_const]
  have hbits : (univ : Finset Bit) = {0, 1} := by
    ext b
    rcases bit_cases b with hb | hb <;> simp [hb]
  have ha : (∑ b : Bit, a b) = 5 / 4 := by
    rw [hbits, sum_insert (by decide : (0 : Bit) ∉ ({1} : Finset Bit)), sum_singleton]
    norm_num [a, show (0 : Bit) ≠ 1 by decide]
  simp_rw [hp, ← Fintype.prod_sum (fun _ : ι => a), ha, prod_const, card_univ]

private theorem lowWeight_bound {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℕ) :
    (((univ : Finset (Cube ι)).filter fun x => weight x < h).card : ℚ) ≤
      (4 : ℚ) ^ h * (5 / 4 : ℚ) ^ Fintype.card ι := by
  classical
  rw [← sum_weight (ι := ι), mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ univ.filter (fun x : Cube ι => weight x < h), (4 : ℚ) ^ h * (1 / 4 : ℚ) ^ weight x := by
      apply sum_le_sum
      intro x hx
      have hi := (mem_filter.mp hx).2.le
      simp only [Nat.cast_one, one_div_pow, mul_one_div]
      exact (le_div_iff₀ (by positivity)).2 (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4) hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private theorem product_bound (h N : ℕ) (hh : 0 < h) (hN : 7 * h ≤ N) :
    (4 : ℚ) ^ h * ((4 : ℚ) ^ h * (5 / 4 : ℚ) ^ N) < (2 : ℚ) ^ N := by
  apply (div_lt_one₀ (by positivity : 0 < (2 : ℚ) ^ N)).mp
  calc
    _ = (16 : ℚ) ^ h * (5 / 8 : ℚ) ^ N := by
      rw [← mul_assoc, ← mul_pow, mul_div_assoc, ← div_pow]
      norm_num
    _ ≤ (16 : ℚ) ^ h * (5 / 8 : ℚ) ^ (7 * h) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN) (by positivity)
    _ = ((16 : ℚ) * (5 / 8 : ℚ) ^ 7) ^ h := by rw [pow_mul, ← mul_pow]
    _ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hh.ne'

private theorem equal_fibers {rows centre : Type} [Fintype rows] [Fintype centre]
    [DecidableEq rows] [DecidableEq centre] {h : ℕ}
    (root : centre) (v : Cube (Fin h)) (x : Cube centre) (hv : v ≠ 0) (hx : x ≠ 0) (hx' : x ≠ 1) :
    ∀ b c : Cube rows, fiberCount (fun a : MatrixFamily rows centre h => evaluate root a v x) b =
      fiberCount (fun a : MatrixFamily rows centre h => evaluate root a v x) c := by
  classical
  have hv' : ∃ l, v l = 1 := by
    by_contra! hn
    exact hv (funext fun l => (bit_cases (v l)).resolve_right (hn l))
  have hx'' : ∃ p, x p + x root = 1 := by
    by_contra! hn
    have hsame (p : centre) : x p = x root := by
      have hz := (bit_cases (x p + x root)).resolve_right (hn p)
      have hr := congrArg (· + x root) hz
      simpa [add_assoc, ZModModule.add_self] using hr
    rcases bit_cases (x root) with hr | hr
    · exact hx (funext fun p => (hsame p).trans hr)
    · exact hx' (funext fun p => (hsame p).trans hr)
  obtain ⟨l₀, hl₀⟩ := hv'
  obtain ⟨p₀, hp₀⟩ := hx''
  intro b c
  let d : MatrixFamily rows centre h := fun q l p => if l = l₀ ∧ p = p₀ then b q + c q else 0
  let e := Equiv.addRight d
  have hshift (a : MatrixFamily rows centre h) : evaluate root (e a) v x = evaluate root a v x + (b + c) := by
    funext q
    have hrow (l : Fin h) : (∑ p, v l * (x p + x root) * d q l p) = if l = l₀ then b q + c q else 0 := by
      by_cases hl : l = l₀
      · subst l
        simp [d, hl₀, hp₀, mul_ite]
      · simp [d, hl]
    have hsum : (∑ l, ∑ p, v l * (x p + x root) * d q l p) = b q + c q := by
      simp [hrow]
    have hstep (l : Fin h) (p : centre) : v l * (x p + x root) * (a q l p + d q l p) =
        v l * (x p + x root) * a q l p + v l * (x p + x root) * d q l p := mul_add _ _ _
    change evaluate root (a + d) v x q = _
    simp only [evaluate, Pi.add_apply, hstep, sum_add_distrib, hsum, add_assoc]
  unfold fiberCount
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr (e.subtypeEquiv (fun a => ?_))
  simp only [mem_filter, mem_univ, true_and]
  rw [hshift]
  have hDiff : c - (b + c) = b := by
    rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub, ZModModule.neg_eq_self]
  rw [← eq_sub_iff_add_eq, hDiff]

private theorem bad_count {rows centre : Type} [Fintype rows] [Fintype centre] {h : ℕ}
    (root : centre) (v : Cube (Fin h)) (x : Cube centre) (hv : v ≠ 0) (hx : x ≠ 0) (hx' : x ≠ 1) : by
    classical
    exact Fintype.card (Cube rows) *
      ((univ : Finset (MatrixFamily rows centre h)).filter fun a => weight (evaluate root a v x) < h).card =
      ((univ : Finset (Cube rows)).filter fun b => weight b < h).card * Fintype.card (MatrixFamily rows centre h) := by
  classical
  let f (a : MatrixFamily rows centre h) := evaluate root a v x
  let low := (univ : Finset (Cube rows)).filter (fun b => weight b < h)
  let common := fiberCount f 0
  have hf (b : Cube rows) : fiberCount f b = common := equal_fibers root v x hv hx hx' b 0
  have htotal : Fintype.card (MatrixFamily rows centre h) = Fintype.card (Cube rows) * common := by
    rw [← sum_fiberCount f]
    simp [hf]
  have hbad : ((univ : Finset (MatrixFamily rows centre h)).filter (fun a => weight (f a) < h)).card =
      low.card * common := by
    calc
      _ = ((univ : Finset (MatrixFamily rows centre h)).filter (fun a => f a ∈ low)).card := by
        congr 1
        ext a
        simp [low]
      _ = ∑ b ∈ low, (univ.filter fun a => f a = b).card :=
        (sum_card_fiberwise_eq_card_filter (univ : Finset (MatrixFamily rows centre h)) low f).symm
      _ = ∑ b ∈ low, fiberCount f b := by
        apply sum_congr rfl
        intro b _
        unfold fiberCount
        congr 1
        ext a
        simp
      _ = _ := by simp [hf]
  change Fintype.card (Cube rows) * _ = low.card * _
  rw [hbad, htotal]
  ring

/-- Even-weight perturbations of an odd row can be chosen so that every nonzero
parameter gives weight at least `h` on every nonzero centre vector. -/
theorem exists_family {rows centre : Type} [Fintype rows] [Fintype centre] (root : centre)
    (h : ℕ) (hh : 0 < h) (hc : Fintype.card centre ≤ h) (hrows : 7 * h ≤ Fintype.card rows) :
    ∃ a : MatrixFamily rows centre h, ∀ v : Cube (Fin h), v ≠ 0 →
      ∀ x : Cube centre, x ≠ 0 → h ≤ weight (evaluate root a v x) := by
  classical
  let Mat := MatrixFamily rows centre h
  let Queries := Cube (Fin h) × Cube centre
  let low := (univ : Finset (Cube rows)).filter fun b => weight b < h
  let bad (q : Queries) : Finset Mat :=
    if q.1 = 0 ∨ q.2 = 0 ∨ q.2 = 1 then ∅ else univ.filter fun a => weight (evaluate root a q.1 q.2) < h
  have hrow (q : Queries) : Fintype.card (Cube rows) * (bad q).card ≤ low.card * Fintype.card Mat := by
    unfold bad
    split
    · simp
    · rename_i hn
      push Not at hn
      exact (bad_count root q.1 q.2 hn.1 hn.2.1 hn.2.2).le
  let union := (univ : Finset Queries).biUnion bad
  have hUnion : Fintype.card (Cube rows) * union.card ≤ Fintype.card Queries * low.card * Fintype.card Mat := by
    calc
      _ ≤ ∑ q, Fintype.card (Cube rows) * (bad q).card := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _q : Queries, low.card * Fintype.card Mat := sum_le_sum fun q _ => hrow q
      _ = _ := by simp [Nat.mul_assoc]
  have hCard (I : Type) [Fintype I] [DecidableEq I] : Fintype.card (Cube I) = 2 ^ Fintype.card I := by
    classical
    simp [ZMod.card]
  have hQueries : Fintype.card Queries ≤ 4 ^ h := by
    change Fintype.card (Cube (Fin h) × Cube centre) ≤ _
    rw [Fintype.card_prod, hCard (Fin h), hCard centre, Fintype.card_fin]
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    calc
      _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_left _ hb
      _ = _ := by rw [← mul_pow]; rfl
  have hStrict : Fintype.card Queries * low.card < Fintype.card (Cube rows) := by
    have hq : (Fintype.card Queries : ℚ) ≤ (4 : ℚ) ^ h := by exact_mod_cast hQueries
    have hl : (low.card : ℚ) ≤ (4 : ℚ) ^ h * (5 / 4 : ℚ) ^ Fintype.card rows := lowWeight_bound h
    have hlt := (mul_le_mul hq hl (Nat.cast_nonneg _) (by positivity)).trans_lt (product_bound h _ hh hrows)
    rw [hCard rows]
    exact_mod_cast hlt
  have hMat : 0 < Fintype.card Mat := Fintype.card_pos_iff.mpr ⟨0⟩
  have hFew : union.card < Fintype.card Mat := by
    have hlt := hUnion.trans_lt (Nat.mul_lt_mul_of_pos_right hStrict hMat)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hFew' : union.card < (univ : Finset Mat).card := by rw [card_univ]; exact hFew
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hFew'
  refine ⟨a, fun v hv x hx => ?_⟩
  by_cases hx' : x = 1
  · subst x
    simp [evaluate_one, weight]
    omega
  · by_contra! hbad
    apply ha
    apply mem_biUnion.mpr
    refine ⟨(v, x), mem_univ _, ?_⟩
    simp [bad, hv, hx, hx', hbad]

end PolynomialPSM.CentreMatrices

open scoped BigOperators
open Finset PolynomialPSM.BooleanCube PolynomialPSM.QuadraticPIR PolynomialPSM.CentreMatrices

namespace PolynomialPSM.DegreeStep

section Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ι} {h : ℕ}

private abbrev Outside (s : Finset ι) := ↥(univ \ s)

private def entry (t : Table ι) (q p : ι) : Bit :=
  t ⟨{q, p}, (card_insert_le _ _).trans (by simp)⟩

omit [Fintype ι] in
private theorem entry_shift (t : Table ι) (x : Cube ι) {q p : ι} (hne : q ≠ p) :
    entry (t + shift x) q p = entry t q p + x q * x p := by
  simp [entry, shift, monomial, prod_insert, hne]

private def psi (root : s) (a : MatrixFamily (Outside s) s h) (v : Cube (Fin h)) (t : Table ι) (q : ι) : Bit :=
  if hq : q ∈ univ \ s then evaluate root a v (fun p : s => entry t q p) ⟨q, hq⟩ else 0

private def selector (root : s) (a : MatrixFamily (Outside s) s h) (v : Cube (Fin h)) (x : Cube ι) (q : ι) : Bit :=
  if hq : q ∈ univ \ s then x q * evaluate root a v (fun p : s => x p) ⟨q, hq⟩ else 0

private theorem psi_shift (root : s) (a : MatrixFamily (Outside s) s h) (v : Cube (Fin h))
    (t : Table ι) (x : Cube ι) (q : ι) :
    psi root a v (t + shift x) q = psi root a v t q + selector root a v x q := by
  by_cases hq : q ∈ univ \ s
  · simp only [psi, selector, dif_pos hq]
    have ht : (fun p : s => entry (t + shift x) q p) =
        (fun p : s => entry t q p) + x q • (fun p : s => x p) := by
      funext p
      have hne : q ≠ p.val := fun he => (mem_sdiff.mp hq).2 (he.symm ▸ p.property)
      rw [entry_shift t x hne]
      rfl
    rw [ht, evaluate_add]
    rcases bit_cases (x q) with hb | hb <;> simp [hb, evaluate]
  · simp [psi, selector, hq]

private theorem psi_zero (root : s) (a : MatrixFamily (Outside s) s h) (t : Table ι) {q : ι}
    (hq : q ∈ univ \ s) : psi root a 0 t q = entry t q root := by
  simp [psi, hq]

private theorem psi_degree (root : s) (a : MatrixFamily (Outside s) s h) (t : Table ι) (q : ι) :
    (fun v => psi root a v t q) ∈ degree (Fin h) 1 := by
  by_cases hq : q ∈ univ \ s
  · simp only [psi, dif_pos hq]
    let b (l : Fin h) (p : s) := (entry t q p + entry t q root) * a ⟨q, hq⟩ l p
    have he : (fun v => evaluate root a v (fun p : s => entry t q p) ⟨q, hq⟩) =
        (fun _ => entry t q root) + ∑ l, ∑ p, b l p • (fun v : Cube (Fin h) => v l) := by
      funext v
      simp only [evaluate, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro p _
      unfold b
      ring
    rw [he]
    exact (degree (Fin h) 1).add_mem (constant_mem _ _) (Submodule.sum_mem _ (fun l _ =>
      Submodule.sum_mem _ (fun p _ => (degree (Fin h) 1).smul_mem (b l p) (coordinate_mem l))))
  · simpa [psi, hq] using constant_mem (ι := Fin h) 0 1

private theorem coefficient_sum (root : s) (a : MatrixFamily (Outside s) s h) (t : Table ι)
    (r : Finset ι) (hr : r ⊆ univ \ s) (hsmall : r.card < h) :
    (∑ v ∈ (univ.erase (0 : Cube (Fin h))), ∏ q ∈ r, psi root a v t q) = ∏ q ∈ r, entry t q root := by
  classical
  have hdeg : (fun v => ∏ q ∈ r, psi root a v t q) ∈ degree (Fin h) r.card := by
    have hp := prod_mem r (fun q v => psi root a v t q) 1 (fun q _ => psi_degree root a t q)
    rw [show (fun v => ∏ q ∈ r, psi root a v t q) = ∏ q ∈ r, (fun v => psi root a v t q) by
      funext v; rw [Finset.prod_apply]]
    simpa only [Nat.one_mul] using hp
  have hsum := BooleanCube.sum_eq_zero (by simpa using hsmall) hdeg
  have h := sum_erase_add (s := (univ : Finset (Cube (Fin h))))
    (f := fun v => ∏ q ∈ r, psi root a v t q) (mem_univ 0)
  rw [hsum] at h
  calc
    _ = -(∏ q ∈ r, psi root a 0 t q) := eq_neg_of_add_eq_zero_left h
    _ = _ := by
      rw [ZModModule.neg_eq_self]
      exact prod_congr rfl (fun q hq => psi_zero root a t (hr hq))

private theorem selector_degree (root : s) (a : MatrixFamily (Outside s) s h) (v : Cube (Fin h))
    (r : Finset ι) (hr : r ⊆ univ \ s) :
    (fun x => monomial ((univ \ s) \ r) (selector root a v x)) ∈
      degree ι (Fintype.card ι - r.card) := by
  have hcard : (univ \ r : Finset ι).card = Fintype.card ι - r.card := by
    rw [card_sdiff_of_subset (subset_univ r), card_univ]
  rw [← hcard]
  apply degree_of_depends
  intro x y hxy
  have hcentre : (fun i : s => x i) = (fun i : s => y i) := by
    funext i
    exact hxy _ (mem_sdiff.mpr ⟨mem_univ _, fun hi => (mem_sdiff.mp (hr hi)).2 i.property⟩)
  unfold monomial
  apply prod_congr rfl
  intro q hq
  have hq' := (mem_sdiff.mp hq).1
  have he := hxy q (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hq).2⟩)
  rw [selector, selector, dif_pos hq', dif_pos hq', he, hcentre]

private theorem bit_mul_eq_one (a b : Bit) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;> simp [ha, hb]

private theorem selector_high (root : s) (a : MatrixFamily (Outside s) s h) (v : Cube (Fin h)) (x : Cube ι)
    (r : Finset ι) (hr : r ⊆ univ \ s) (hsmall : r.card < h)
    (hg : ∀ u : Cube s, u ≠ 0 → h ≤ weight (evaluate root a v u)) :
    monomial ((univ \ s) \ r) (selector root a v x) = monomial (univ \ r) x := by
  let xc : Cube s := fun i => x i
  have hbit (q : ι) (hq : q ∈ univ \ s) : selector root a v x q = 1 ↔
      x q = 1 ∧ evaluate root a v xc ⟨q, hq⟩ = 1 := by
    rw [selector, dif_pos hq, bit_mul_eq_one]
  rw [monomial_eq_ite, monomial_eq_ite]
  congr 1
  apply propext
  constructor
  · intro hs
    have hRows : (univ.filter fun i : Outside s => evaluate root a v (xc + 1) i = 1).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆ r := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hq
      by_contra hir
      have hOne := ((hbit i.val i.property).mp (hs i.val (mem_sdiff.mpr ⟨i.property, hir⟩))).2
      have hVal := (mem_filter.mp hi).2
      rw [evaluate_add, evaluate_one, Pi.add_apply, hOne] at hVal
      exact (show (1 : Bit) + 1 ≠ 1 by decide) hVal
    have hWeight : weight (evaluate root a v (xc + 1)) ≤ r.card := by
      simpa [weight] using card_le_card hRows
    have hz : xc + 1 = 0 := by
      by_contra he
      exact (not_le_of_gt hsmall) ((hg _ he).trans hWeight)
    have hxOne : xc = 1 := by
      have he := congrArg (· + (1 : Cube s)) hz
      simpa [add_assoc, ZModModule.add_self] using he
    intro i hi
    by_cases hsi : i ∈ s
    · exact congrFun hxOne ⟨i, hsi⟩
    · have hOutside : i ∈ univ \ s := mem_sdiff.mpr ⟨mem_univ _, hsi⟩
      exact ((hbit i hOutside).mp (hs i (mem_sdiff.mpr ⟨hOutside, (mem_sdiff.mp hi).2⟩))).1
  · intro hx q hq
    have hq1 := (mem_sdiff.mp hq).1
    apply (hbit q hq1).mpr
    have hcentre : xc = 1 := by
      funext i
      exact hx _ (mem_sdiff.mpr ⟨mem_univ _, fun hi => (mem_sdiff.mp (hr hi)).2 i.property⟩)
    exact ⟨hx q (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hq).2⟩), by simp [hcentre]⟩

private def smallSubsets (d : Finset ι) (h : ℕ) : Finset (Finset ι) :=
  d.powerset.filter (fun r => r.card < h)

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_smallSubsets {d r : Finset ι} :
    r ∈ smallSubsets d h ↔ r ⊆ d ∧ r.card < h := by simp [smallSubsets]

private theorem centre_expansion (root : s) (hh : 0 < h) (hs : s.card ≤ h) (hN : 8 * h ≤ Fintype.card ι) :
    ∃ ans : Table ι → Bit, ∀ t : Table ι, ∃ lo : degree ι (Fintype.card ι - h), ∀ x : Cube ι,
      ans (t + shift x) = (∑ r ∈ smallSubsets (univ \ s) h,
        monomial (univ \ r) x * ∏ q ∈ r, entry t q root) + (lo : CubeFn ι) x := by
  classical
  let D : Finset ι := univ \ s
  have hC : Fintype.card s ≤ h := by simpa using hs
  have hD : 7 * h ≤ Fintype.card (Outside s) := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ s), card_univ]
    omega
  obtain ⟨a, ha⟩ := exists_family (rows := Outside s) root h hh hC hD
  let V := univ.erase (0 : Cube (Fin h))
  let L := D.powerset.filter (fun r => ¬ r.card < h)
  let ans (t : Table ι) : Bit := ∑ v ∈ V, ∏ q ∈ D, psi root a v t q
  let coeff (t : Table ι) (v : Cube (Fin h)) (r : Finset ι) := ∏ q ∈ r, psi root a v t q
  let lo (t : Table ι) : CubeFn ι := ∑ v ∈ V, ∑ r ∈ L,
    coeff t v r • (fun x => monomial (D \ r) (selector root a v x))
  have hLow (t : Table ι) : lo t ∈ degree ι (Fintype.card ι - h) := by
    apply Submodule.sum_mem
    intro v _
    apply Submodule.sum_mem
    intro r hr
    have hr' := mem_filter.mp hr
    exact (degree ι (Fintype.card ι - h)).smul_mem _
      (degree_mono (Nat.sub_le_sub_left (Nat.le_of_not_gt hr'.2) _)
        (selector_degree root a v r (mem_powerset.mp hr'.1)))
  refine ⟨ans, fun t => ⟨⟨lo t, hLow t⟩, ?_⟩⟩
  intro x
  have hSplit (v : Cube (Fin h)) (hv : v ∈ V) : (∏ q ∈ D, psi root a v (t + shift x) q) =
      (∑ r ∈ smallSubsets D h, coeff t v r * monomial (univ \ r) x) +
      (∑ r ∈ L, coeff t v r * monomial (D \ r) (selector root a v x)) := by
    simp only [psi_shift]
    rw [Finset.prod_add]
    unfold coeff
    change (∑ r ∈ D.powerset, (∏ q ∈ r, psi root a v t q) * monomial (D \ r) (selector root a v x)) = _
    rw [← sum_filter_add_sum_filter_not D.powerset (fun r : Finset ι => r.card < h)]
    congr 1
    apply sum_congr rfl
    intro r hr
    have ⟨hr', hrh⟩ := mem_smallSubsets.mp hr
    rw [selector_high root a v x r hr' hrh (ha v (mem_erase.mp hv).1)]
  have hHigh :
      (∑ v ∈ V, ∑ r ∈ smallSubsets D h, coeff t v r * monomial (univ \ r) x) =
      ∑ r ∈ smallSubsets D h, monomial (univ \ r) x * ∏ q ∈ r, entry t q root := by
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    have ⟨hr', hrh⟩ := mem_smallSubsets.mp hr
    rw [← sum_mul]
    change (∑ v ∈ V, ∏ q ∈ r, psi root a v t q) * monomial (univ \ r) x = _
    rw [coefficient_sum root a t r hr' hrh, mul_comm]
  unfold ans
  rw [sum_congr rfl hSplit, sum_add_distrib, hHigh]
  simp only [lo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

omit [Fintype ι] in
private theorem cube_card_cast (u : Finset ι) : ((2 ^ u.card : ℕ) : Bit) = if u = ∅ then 1 else 0 := by
  by_cases hu : u = ∅
  · simp [hu]
  · rw [Nat.cast_pow, show ((2 : ℕ) : Bit) = 0 by decide,
      zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hu)), if_neg hu]

omit [Fintype ι] in
private theorem disjoint_powerset (u r : Finset ι) : u.powerset.filter (fun w => Disjoint r w) = (u \ r).powerset := by
  ext w
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hw, hd⟩ i hi
    exact mem_sdiff.mpr ⟨hw hi, fun hir => Finset.disjoint_left.mp hd hir hi⟩
  · intro hw
    exact ⟨fun _ hi => (mem_sdiff.mp (hw hi)).1, Finset.disjoint_left.mpr
      (fun i hir hi => (mem_sdiff.mp (hw hi)).2 hir)⟩

omit [Fintype ι] in
private theorem cancellation (E r : Finset ι) (hr : r ∈ smallSubsets E h) :
    (∑ u ∈ smallSubsets E h, ∑ w ∈ u.powerset, if Disjoint r w then (1 : Bit) else 0) =
      if r = ∅ then 1 else 0 := by
  classical
  have sumInner (u : Finset ι) : (∑ w ∈ u.powerset, if Disjoint r w then (1 : Bit) else 0) =
      if u ⊆ r then 1 else 0 := by
    rw [← sum_filter, disjoint_powerset, sum_const, nsmul_one, card_powerset, cube_card_cast]
    simp only [sdiff_eq_empty_iff_subset]
  simp_rw [sumInner, ← sum_filter]
  have ⟨hrE, hrh⟩ := mem_smallSubsets.mp hr
  have hFilt : (smallSubsets E h).filter (fun u => u ⊆ r) = r.powerset := by
    ext u
    simp only [mem_filter, mem_smallSubsets, mem_powerset]
    exact ⟨And.right, fun hu => ⟨⟨hu.trans hrE, (card_le_card hu).trans_lt hrh⟩, hu⟩⟩
  rw [hFilt, sum_const, nsmul_one, card_powerset, cube_card_cast]

omit [Fintype ι] in
private theorem all_centres_cancel (E : Finset ι) (hh : 0 < h) (g : Finset ι → Bit) :
    (∑ u ∈ smallSubsets E h, ∑ w ∈ u.powerset, ∑ r ∈ (smallSubsets E h).filter (fun r => Disjoint r w),
      g r) = g ∅ := by
  classical
  have hSwap (u : Finset ι) :
      (∑ w ∈ u.powerset, ∑ r ∈ (smallSubsets E h).filter (fun r => Disjoint r w), g r) =
      ∑ r ∈ smallSubsets E h, ∑ w ∈ u.powerset, (if Disjoint r w then (1 : Bit) else 0) * g r := by
    simp_rw [sum_filter, ite_mul, one_mul, zero_mul]
    exact sum_comm
  simp_rw [hSwap]
  rw [sum_comm]
  have hTerm (r : Finset ι) (hr : r ∈ smallSubsets E h) :
      (∑ u ∈ smallSubsets E h, ∑ w ∈ u.powerset, (if Disjoint r w then (1 : Bit) else 0) * g r) =
        if r = ∅ then g r else 0 := by
    simp_rw [← sum_mul]
    rw [cancellation E r hr, ite_mul, one_mul, zero_mul]
  rw [sum_congr rfl hTerm, sum_eq_single ∅]
  · simp
  · intro r _ hr
    simp [hr]
  · exact fun hne => (hne (mem_smallSubsets.mpr ⟨empty_subset _, by simpa using hh⟩)).elim

private theorem step_large (root : ι) (hh : 0 < h) (hN : 8 * h ≤ Fintype.card ι) :
    Step ι (Fintype.card ι - h) := by
  classical
  let E := univ.erase root
  let U := smallSubsets E h
  let high (t : Table ι) (x : Cube ι) (r : Finset ι) :=
    monomial (univ \ r) x * ∏ q ∈ r, entry t q root
  have hCentres (w : Finset ι) (hw : w ∈ U) : ∃ a : Table ι → Bit, ∀ t : Table ι,
      ∃ lo : degree ι (Fintype.card ι - h), ∀ x : Cube ι,
        a (t + shift x) = (∑ r ∈ U.filter (fun r => Disjoint r w), high t x r) + (lo : CubeFn ι) x := by
    have ⟨hwE, hwh⟩ := mem_smallSubsets.mp hw
    have hNot : root ∉ w := fun he => (mem_erase.mp (hwE he)).1 rfl
    have hCard : (insert root w).card ≤ h := by rw [card_insert_of_notMem hNot]; omega
    obtain ⟨a, ha⟩ := centre_expansion (s := insert root w) ⟨root, mem_insert_self _ _⟩ hh hCard hN
    have hEq : smallSubsets (univ \ insert root w) h = U.filter (fun r => Disjoint r w) := by
      ext r
      simp only [U, mem_filter, mem_smallSubsets]
      constructor
      · rintro ⟨hr, hrh⟩
        refine ⟨⟨fun i hi => ?_, hrh⟩, Finset.disjoint_left.mpr ?_⟩
        · have hn := (mem_sdiff.mp (hr hi)).2
          exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ mem_insert_self root w), mem_univ _⟩
        · intro i hir hiw
          exact (mem_sdiff.mp (hr hir)).2 (mem_insert_of_mem hiw)
      · rintro ⟨⟨hr, hrh⟩, hdisj⟩
        refine ⟨fun i hi => mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hrh⟩
        intro hin
        rcases mem_insert.mp hin with he | he
        · exact (mem_erase.mp (hr hi)).1 he
        · exact Finset.disjoint_left.mp hdisj hi he
    refine ⟨a, fun t => ?_⟩
    obtain ⟨lo, hlo⟩ := ha t
    exact ⟨lo, fun x => by simpa only [hEq, high] using hlo x⟩
  choose centreAns hCentreAns using hCentres
  choose centreLow centreSpec using hCentreAns
  let apart (w : Finset ι) : Table ι → Bit := if hw : w ∈ U then centreAns w hw else fun _ => 0
  let lpart (w : Finset ι) (t : Table ι) : degree ι (Fintype.card ι - h) :=
    if hw : w ∈ U then centreLow w hw t else 0
  let low (t : Table ι) : degree ι (Fintype.card ι - h) := ∑ u ∈ U, ∑ w ∈ u.powerset, lpart w t
  let ans (t : Table ι) : Bit := ∑ u ∈ U, ∑ w ∈ u.powerset, apart w t
  have hExpansion (u : Finset ι) (hu : u ∈ U) (w : Finset ι) (hw : w ∈ u.powerset) (t : Table ι) (x : Cube ι) :
      apart w (t + shift x) = (∑ r ∈ U.filter (fun r => Disjoint r w), high t x r) + (lpart w t : CubeFn ι) x := by
    have hwu := mem_powerset.mp hw
    have ⟨huE, huh⟩ := mem_smallSubsets.mp hu
    have hW : w ∈ U := mem_smallSubsets.mpr ⟨hwu.trans huE, (card_le_card hwu).trans_lt huh⟩
    simpa only [apart, lpart, dif_pos hW] using centreSpec w hW t x
  refine ⟨ans, fun t => ?_⟩
  have hAns (x : Cube ι) : ans (t + shift x) = monomial univ x + (low t : CubeFn ι) x := by
    unfold ans
    calc
      _ = ∑ u ∈ U, ∑ w ∈ u.powerset, ((∑ r ∈ U.filter (fun r => Disjoint r w), high t x r) +
          (lpart w t : CubeFn ι) x) := sum_congr rfl (fun u hu => sum_congr rfl (fun w hw => hExpansion u hu w hw t x))
      _ = _ := by
        simp_rw [sum_add_distrib]
        rw [all_centres_cancel E hh (high t x)]
        simp [high, low, Finset.sum_apply]
  have heq : (fun x => ans (t + shift x) + monomial univ x) = (low t : CubeFn ι) := by
    funext x
    rw [hAns, add_right_comm, ZModModule.add_self, zero_add]
  rw [heq]
  exact (low t).property

private theorem step_small : Step ι (Fintype.card ι - 1) := by
  classical
  let query (t : Table ι) (i : ι) := t ⟨{i}, by simp⟩
  let ans (t : Table ι) : Bit := ∏ i, query t i
  refine ⟨ans, fun t => ?_⟩
  let nonemptySets := (univ : Finset (Finset ι)).erase ∅
  let term (r : Finset ι) : CubeFn ι := (∏ i ∈ r, query t i) • monomial (univ \ r)
  have hLow : (∑ r ∈ nonemptySets, term r) ∈ degree ι (Fintype.card ι - 1) := by
    apply Submodule.sum_mem
    intro r hr
    have h1 : 1 ≤ r.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hr).1)
    exact (degree ι (Fintype.card ι - 1)).smul_mem _ (monomial_mem _ (by
      rw [card_sdiff_of_subset (subset_univ r), card_univ]; omega))
  have hShift (x : Cube ι) (i : ι) : query (t + shift x) i = query t i + x i := by
    simp [query, shift, monomial]
  have hSum : (fun x => ans (t + shift x) + monomial univ x) = ∑ r ∈ nonemptySets, term r := by
    funext x
    simp only [ans, hShift, Finset.prod_add, powerset_univ, Finset.sum_apply, term, Pi.smul_apply, smul_eq_mul]
    have hs := sum_erase_add (s := (univ : Finset (Finset ι)))
      (f := fun r => (∏ i ∈ r, query t i) * monomial (univ \ r) x) (mem_univ ∅)
    change (∑ r : Finset ι, (∏ i ∈ r, query t i) * monomial (univ \ r) x) + monomial univ x = _
    rw [← hs, prod_empty, one_mul, sdiff_empty, add_assoc, ZModModule.add_self, add_zero]
  rw [hSum]
  exact hLow

end Centre

/-- Every nonzero degree falls by at least one sixteenth in a single quadratic step. -/
theorem hasSteps : HasSteps := by
  intro ι inst
  classical
  let n := Fintype.card ι
  by_cases hn : n < 8
  · have hNext : nextDegree n = n - 1 := by unfold nextDegree; omega
    rw [hNext]
    exact step_small
  · have h := Nat.le_of_not_gt hn
    have hnpos : 0 < Fintype.card ι := by dsimp [n] at *; omega
    let root := Classical.choice (Fintype.card_pos_iff.mp hnpos)
    have hNext : nextDegree n = n - n / 8 := by unfold nextDegree; omega
    rw [hNext]
    exact step_large root (by omega) (by omega)

theorem quadraticXorPIR : QuadraticAt 16 := quadraticXorPIR_of_steps hasSteps

end PolynomialPSM.DegreeStep
end

section
open scoped BigOperators Topology
open Filter Finset

namespace PolynomialPSM
namespace DistanceEntropy

private noncomputable def alternatingSum (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f j

private theorem alternatingSum_succ (n : ℕ) (f : ℕ → ℝ) :
    alternatingSum (n + 1) f = alternatingSum n f - alternatingSum n (fun j => f (j + 1)) := by
  have hPascal (j : ℕ) :
      (-1 : ℝ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℝ) * f (j + 1) =
        (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1) : ℝ) * f (j + 1) -
        (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (j + 1) := by
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have hLeading :
      (∑ j ∈ range (n + 1), (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1) : ℝ) * f (j + 1)) + f 0 =
        alternatingSum n f := by
    calc
      _ = ∑ j ∈ range (n + 1 + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f j := by
        conv => rhs; rw [sum_range_succ']
        simp
      _ = _ := by
        rw [sum_range_succ]
        simp [alternatingSum]
  unfold alternatingSum at ⊢
  conv => lhs; rw [sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, hPascal, sum_sub_distrib]
  unfold alternatingSum at hLeading
  rw [← hLeading]
  ring

private theorem alternatingSum_sub (n : ℕ) (f g : ℕ → ℝ) :
    alternatingSum n (fun j => f j - g j) = alternatingSum n f - alternatingSum n g := by
  simp [alternatingSum, mul_sub, sum_sub_distrib]

private theorem alternatingSum_const (n : ℕ) (c : ℝ) : alternatingSum (n + 1) (fun _ => c) = 0 := by
  rw [alternatingSum_succ, sub_self]

private noncomputable def logSum (n : ℕ) (x : ℝ) : ℝ :=
  alternatingSum n (fun j => Real.log (x + j))

private noncomputable def reciprocalSum (n : ℕ) (x : ℝ) : ℝ :=
  alternatingSum n (fun j => (x + j)⁻¹)

private noncomputable def risingProduct (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ range (n + 1), (x + j)

private theorem risingProduct_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < risingProduct n x := by
  exact prod_pos (fun j _ => add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg j))

private theorem risingProduct_succ_right (n : ℕ) (x : ℝ) :
    risingProduct (n + 1) x = risingProduct n x * (x + (n + 1 : ℕ)) := by
  rw [risingProduct, prod_range_succ, risingProduct]

private theorem risingProduct_succ_left (n : ℕ) (x : ℝ) :
    risingProduct (n + 1) x = risingProduct n (x + 1) * x := by
  rw [risingProduct, prod_range_succ', risingProduct, Nat.cast_zero, add_zero]
  congr 1
  apply prod_congr rfl
  intro j _
  push_cast
  ring

private theorem reciprocalSum_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    reciprocalSum n x = (n.factorial : ℝ) / risingProduct n x := by
  induction n generalizing x with
  | zero => simp [reciprocalSum, alternatingSum, risingProduct]
  | succ n ih =>
    have hsucc : reciprocalSum (n + 1) x = reciprocalSum n x - reciprocalSum n (x + 1) := by
      unfold reciprocalSum
      rw [alternatingSum_succ]
      congr 1
      apply congrArg (alternatingSum n)
      funext j
      push_cast
      ring
    have hx1 : 0 < x + 1 := by positivity
    have hprod : risingProduct (n + 1) x ≠ 0 := (risingProduct_pos _ hx).ne'
    rw [hsucc, ih hx, ih hx1, Nat.factorial_succ, Nat.cast_mul]
    calc
      _ = (n.factorial : ℝ) * (x + (n + 1 : ℕ)) / risingProduct (n + 1) x -
          (n.factorial : ℝ) * x / risingProduct (n + 1) x := by
        congr 1
        · rw [risingProduct_succ_right]
          field_simp [(risingProduct_pos n hx).ne', show x + (n + 1 : ℕ) ≠ 0 by positivity]
        · rw [risingProduct_succ_left]
          field_simp [(risingProduct_pos n hx1).ne', hx.ne']
      _ = _ := by rw [← sub_div]; ring

private theorem hasDerivAt_logSum (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logSum n) ((n.factorial : ℝ) / risingProduct n x) x := by
  rw [← reciprocalSum_eq n hx]
  unfold logSum reciprocalSum alternatingSum
  apply HasDerivAt.fun_sum
  intro j _
  have h := (Real.hasDerivAt_log (show x + (j : ℝ) ≠ 0 by positivity)).comp x
    ((hasDerivAt_id x).add_const (j : ℝ))
  simpa only [Function.comp_def, id_eq, mul_one] using
    h.const_mul ((-1 : ℝ) ^ j * (n.choose j : ℝ))

private theorem risingProduct_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    risingProduct n x ≤ ((n + 1).factorial : ℝ) * x ^ (n + 1) := by
  calc
    _ ≤ ∏ j ∈ range (n + 1), ((j + 1 : ℕ) : ℝ) * x := by
      apply Finset.prod_le_prod
      · intro j _
        positivity
      · intro j _
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hx)]
    _ = _ := by
      rw [prod_mul_distrib, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      simp

private theorem reciprocalSum_lower (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1 / (((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) ≤ (n.factorial : ℝ) / risingProduct n x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hden : 0 < risingProduct n x := risingProduct_pos n hx'
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hnum : 0 < (((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) := by positivity
  apply (div_le_div_iff₀ hnum hden).2
  have h := risingProduct_le n hx
  rw [Nat.factorial_succ, Nat.cast_mul] at h
  simpa [mul_comm, mul_assoc, mul_left_comm] using h

private theorem tendsto_logSum_succ (n : ℕ) : Tendsto (logSum (n + 1)) atTop (𝓝 0) := by
  have hEq : logSum (n + 1) =ᶠ[atTop] fun x =>
      alternatingSum (n + 1) (fun j => Real.log (1 + j * x⁻¹)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hj (j : ℕ) : Real.log (1 + j * x⁻¹) = Real.log (x + j) - Real.log x := by
      rw [show 1 + (j : ℝ) * x⁻¹ = (x + j) / x by field_simp [hx'.ne'], Real.log_div]
      · positivity
      · exact hx'.ne'
    simp_rw [hj, alternatingSum_sub, alternatingSum_const, sub_zero, logSum]
  apply Tendsto.congr' hEq.symm
  have hj (j : ℕ) : Tendsto (fun x : ℝ => Real.log (1 + j * x⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul (j : ℝ))
    have h1 : Tendsto (fun x : ℝ => 1 + j * x⁻¹) atTop (𝓝 1) := by simpa using h
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have h := tendsto_finsetSum (range (n + 1 + 1)) (fun j _ =>
    (hj j).const_mul ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)))
  simpa [alternatingSum] using h

private theorem hasDerivAt_inversePower (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ => (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * (z ^ m)⁻¹)
      (-(1 / (((m + 1 : ℕ) : ℝ) * x ^ (m + 1)))) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := ((hasDerivAt_pow (m + 1) x).inv (pow_ne_zero _ hx.ne')).const_mul
    (1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ)))
  convert h using 1 <;> first
    | rfl
    | simp only [Nat.add_sub_cancel, pow_succ' x (m + 1), pow_succ' x m]
      field_simp [hx.ne', pow_ne_zero _ hx.ne', show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        show ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]

/-- A finite-difference logarithm bound. The derivative is a reciprocal rising product,
which dominates the derivative of the inverse-power comparison function. -/
private theorem logSum_bound (n : ℕ) :
    1 / ((((n + 1 : ℕ) : ℝ)) * ((n + 1 + 1 : ℕ) : ℝ)) ≤ -logSum (n + 1) 1 := by
  let m := n + 1
  let c : ℝ := 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
  let f (x : ℝ) := logSum m x + c * (x ^ m)⁻¹
  have hDeriv (x : ℝ) (hx : 0 < x) : HasDerivAt f
      ((m.factorial : ℝ) / risingProduct m x - 1 / (((m + 1 : ℕ) : ℝ) * x ^ (m + 1))) x := by
    exact (hasDerivAt_logSum m hx).add (hasDerivAt_inversePower m (Nat.succ_pos n) hx)
  have hMono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (hDeriv x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      exact (hDeriv x (zero_lt_one.trans_le hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      rw [(hDeriv x (zero_lt_one.trans_le hx')).deriv]
      exact sub_nonneg.mpr (reciprocalSum_lower m hx')
  have hPow : Tendsto (fun x : ℝ => (x ^ m)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow, show m ≠ 0 from Nat.succ_ne_zero n] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow m
  have hLim : Tendsto f atTop (𝓝 0) := by
    simpa [f, m] using (tendsto_logSum_succ n).add (hPow.const_mul c)
  have hOne : f 1 ≤ 0 := ge_of_tendsto hLim (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact hMono (by simp) hx hx)
  have hAtOne : f 1 = logSum m 1 + c := by simp [f]
  rw [hAtOne] at hOne
  change c ≤ -logSum m 1
  linarith

private theorem entropy_difference (n : ℕ) :
    distanceEntropy (n + 1 + 1) true - distanceEntropy (n + 1 + 1) false =
      1 / ((2 : ℝ) ^ n * Real.log 2) * (-logSum (n + 1) 1) := by
  classical
  let m := n + 1
  let k := m + 1
  let a : ℝ := (2 : ℝ) ^ n
  let den : ℝ := (k : ℝ) * a
  let logTwo := Real.log (2 : ℝ)
  let term (d : ℕ) := (k.choose d : ℝ) * (-(((d : ℝ) / den) * Real.log ((d : ℝ) / den)) / logTwo)
  have hk : k - 2 = n := by dsimp [k, m]; omega
  have hden : 0 < den := by dsimp [den, a, k, m]; positivity
  have hlog : 0 < logTwo := Real.log_pos (by norm_num)
  have hsign (d : ℕ) :
      (if d % 2 = 1 then term d else 0) - (if d % 2 = 1 then 0 else term d) =
        (-(-1 : ℝ) ^ d) * term d := by
    rw [neg_one_pow_eq_pow_mod_two d]
    by_cases hd : d % 2 = 1
    · simp [hd]
    · have hz : d % 2 = 0 := by omega
      simp [hz]
  have hTerms : distanceEntropy k true - distanceEntropy k false =
      ∑ d ∈ Icc 1 k, (-(-1 : ℝ) ^ d) * term d := by
    unfold distanceEntropy
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    by_cases hd : d % 2 = 1
    · simpa [term, den, a, hk, logTwo, hd, show d % 2 ≠ 0 by omega] using hsign d
    · simpa [term, den, a, hk, logTwo, hd, show d % 2 = 0 by omega] using hsign d
  have hRange : (∑ d ∈ Icc 1 k, (-(-1 : ℝ) ^ d) * term d) =
      ∑ j ∈ range (m + 1), (-(-1 : ℝ) ^ (j + 1)) * term (j + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.add_comm 1]
    rfl
  have hmcoeff : (k : ℝ) / (den * logTwo) = 1 / (a * logTwo) := by
    unfold den
    field_simp [show (k : ℝ) ≠ 0 by dsimp [k, m]; positivity,
      show a ≠ 0 by dsimp [a]; positivity, hlog.ne']
  have hTerm (j : ℕ) :
      (-(-1 : ℝ) ^ (j + 1)) * term (j + 1) =
        -((k : ℝ) / (den * logTwo) *
          ((-1 : ℝ) ^ j * (m.choose j : ℝ) * Real.log ((j + 1 : ℕ) / den))) := by
    have hcoeff : (k : ℝ) * (m.choose j : ℝ) = (k.choose (j + 1) : ℝ) * (j + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    unfold term
    rw [pow_succ]
    calc
      _ = -(((-1 : ℝ) ^ j * ((k.choose (j + 1) : ℝ) * (j + 1 : ℕ))) *
          Real.log ((j + 1 : ℕ) / den) / (den * logTwo)) := by ring
      _ = _ := by rw [← hcoeff]; ring
  have hNormalize : alternatingSum m (fun j => Real.log ((j + 1 : ℕ) / den)) = logSum m 1 := by
    have heq (j : ℕ) : Real.log ((j + 1 : ℕ) / den) = Real.log (1 + (j : ℝ)) - Real.log den := by
      rw [Real.log_div (by positivity) hden.ne', Nat.cast_add, Nat.cast_one, add_comm (j : ℝ)]
    simp_rw [heq, alternatingSum_sub, show m = n + 1 from rfl, alternatingSum_const, sub_zero, logSum]
  change distanceEntropy k true - distanceEntropy k false = (1 / (a * logTwo)) * (-logSum m 1)
  rw [hTerms, hRange]
  simp_rw [hTerm, sum_neg_distrib, ← mul_sum]
  change -((k : ℝ) / (den * logTwo) * alternatingSum m _) = _
  rw [hNormalize, hmcoeff, mul_neg]

end DistanceEntropy

open DistanceEntropy in
/-- The gap between the odd- and even-distance transcript entropies in bits. -/
theorem distanceEntropyGap : EntropyGap := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 1 := ⟨k - 2, by omega⟩
  rw [entropy_difference]
  have h : 0 < (2 : ℝ) ^ n * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logSum_bound n) (one_div_nonneg.mpr h.le))
  rw [show n + 1 + 1 - 2 = n by omega, show n + 1 + 1 - 1 = n + 1 by omega]
  ring_nf
  exact le_rfl

end PolynomialPSM
end

section
open scoped BigOperators

namespace PolynomialPSM
namespace ExactCompiler

private theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]

/-- The repaired sampler decodes correctly on every tape and remains close enough within each
output class that the exact correction fits in the mixture's `1 / 2^n` mass. -/
private theorem exists_repairedTape {n : ℕ} (f : Bits n → Bool) (p : Protocol (Fin n))
    (herror : ∀ x, 2 ^ (4 * n + 6) * p.errorCount f x ≤ 2 ^ p.seedBits)
    (hclose : ∀ x y, f x = f y → 2 ^ (4 * n + 6) * p.distanceCount x y ≤ 2 ^ p.seedBits) :
    ∃ repair : Bits p.seedBits → Bits p.seedBits, ∃ distance : ℕ,
      (∀ x r, p.decode (p.transcript x (repair r)) = f x) ∧
      (∀ x y, f x = f y → lawDistance (p.transcript x ∘ repair) (p.transcript y ∘ repair) ≤ distance) ∧
      (2 ^ n - 1) * (2 ^ p.seedBits + 2 ^ n * distance) ≤ 2 ^ n * 2 ^ p.seedBits := by
  classical
  let N : ℕ := 2 ^ n
  let S : ℕ := 2 ^ p.seedBits
  let A : ℕ := 2 ^ (4 * n + 6)
  let maxBad := S / A
  have hN : 0 < N := by exact pow_pos (by decide) _
  have hS : 0 < S := by exact pow_pos (by decide) _
  have hA : 0 < A := by exact pow_pos (by decide) _
  have hscale : A = N ^ 4 * 64 := by
    simp only [A, N, ← pow_mul, ← pow_add, show (64 : ℕ) = 2 ^ 6 by decide]
    congr 1
    omega
  have hmax : A * maxBad ≤ S := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA).mp (le_refl maxBad)
  have hAN : N < A := by
    have h : N ≤ N ^ 4 := by simpa using Nat.pow_le_pow_right hN (show 1 ≤ 4 by decide)
    rw [hscale]
    omega
  have hbudget : N * maxBad < S := by
    rcases Nat.eq_zero_or_pos maxBad with h | h
    · simpa [h] using hS
    · exact (Nat.mul_lt_mul_of_pos_right hAN h).trans_le hmax
  let passes (x : Bits n) (r : Bits p.seedBits) := decide (p.decode (p.transcript x r) = f x)
  have herr (x : Bits n) : fiberCount (passes x) false ≤ maxBad := by
    have he : fiberCount (passes x) false = p.errorCount f x := by
      simp [passes, Protocol.errorCount, fiberCount]
    rw [he, Nat.le_div_iff_mul_le hA, Nat.mul_comm]
    exact herror x
  obtain ⟨bad, repair, hbad, hpass, hrepair⟩ := replaceBadSeeds passes maxBad herr (by
    simpa only [card_bits] using hbudget)
  let distance := (1 + 2 * N) * maxBad
  have hagree (x : Bits n) (r : Bits p.seedBits) (hr : r ∉ bad) :
      (p.transcript x ∘ repair) r = p.transcript x r := by simp [hrepair r hr]
  refine ⟨repair, distance, ?_, ?_, ?_⟩
  · intro x r
    simpa [passes] using hpass x r
  · intro x y hxy
    have h₁ : lawDistance (p.transcript x ∘ repair) (p.transcript x) ≤ bad.card :=
      distanceCount_le_of_agree_off _ _ bad (hagree x)
    have h₂ : lawDistance (p.transcript y) (p.transcript y ∘ repair) ≤ bad.card :=
      distanceCount_le_of_agree_off _ _ bad (fun r hr => (hagree y r hr).symm)
    have hd : lawDistance (p.transcript x) (p.transcript y) ≤ maxBad := by
      rw [lawDistance_eq_protocol, Nat.le_div_iff_mul_le hA, Nat.mul_comm]
      exact hclose x y hxy
    have hbad' : bad.card ≤ N * maxBad := by simpa only [card_bits] using hbad
    calc
      _ ≤ lawDistance (p.transcript x ∘ repair) (p.transcript x) +
          (lawDistance (p.transcript x) (p.transcript y) +
            lawDistance (p.transcript y) (p.transcript y ∘ repair)) :=
        (lawDistance_triangle _ (p.transcript x) _).trans
          (Nat.add_le_add_left (lawDistance_triangle _ (p.transcript y) _) _)
      _ ≤ distance := by
        dsimp [distance]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
  · change (N - 1) * (S + N * distance) ≤ N * S
    have hCoeff : (N - 1) * (N * (1 + 2 * N)) ≤ A := by
      calc
        _ ≤ N * (N * (4 * N)) := Nat.mul_le_mul (Nat.sub_le ..)
          (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * N ^ 3 := by ring
        _ ≤ A := by
          rw [hscale, Nat.mul_comm (N ^ 4)]
          exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hN (by decide))
    have hExtra : (N - 1) * (N * distance) ≤ S := by
      calc
        _ = ((N - 1) * (N * (1 + 2 * N))) * maxBad := by dsimp [distance]; ring
        _ ≤ A * maxBad := Nat.mul_le_mul_right _ hCoeff
        _ ≤ S := hmax
    rw [Nat.mul_add]
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ N from hN), Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hExtra _

/-- Count the disjoint cases where the hidden guess matches or differs from the input. -/
private theorem fiberCount_switch {α ρ τ : Type} [Fintype α] [Fintype ρ] [DecidableEq α]
    (x : α) (base correction : ρ → τ) (t : τ) :
    fiberCount (fun r : α × ρ => if r.1 = x then correction r.2 else base r.2) t =
      (Fintype.card α - 1) * fiberCount base t + fiberCount correction t := by
  classical
  let ordinary := (Finset.univ.erase x).product (Finset.univ.filter fun r => base r = t)
  let corrected := ({x} : Finset α).product (Finset.univ.filter fun r => correction r = t)
  have hsets : (Finset.univ.filter fun r : α × ρ => (if r.1 = x then correction r.2 else base r.2) = t) =
      ordinary ∪ corrected := by
    ext ⟨a, r⟩
    by_cases ha : a = x <;> simp [ordinary, corrected, ha, Ne.symm]
  have hdisj : Disjoint ordinary corrected := by
    rw [Finset.disjoint_left]
    intro r h₁ h₂
    exact (Finset.mem_erase.mp (Finset.mem_product.mp h₁).1).1
      (Finset.mem_singleton.mp (Finset.mem_product.mp h₂).1)
  rw [fiberCount, hsets, Finset.card_union_of_disjoint hdisj]
  simp [ordinary, corrected, fiberCount, Finset.card_erase_of_mem]

/-- For each reachable output, choose a common corrected law and realize its correction
using a fair tape of the original length. -/
private theorem exists_correctionSampler {n s : ℕ} {τ : Type} [Fintype τ]
    (f : Bits n → Bool) (decode : τ → Bool) (sample : Bits n → Bits s → τ) (distance : ℕ)
    (hc : ∀ x r, decode (sample x r) = f x)
    (hclose : ∀ x y, f x = f y → lawDistance (sample x) (sample y) ≤ distance)
    (hbudget : (2 ^ n - 1) * (2 ^ s + 2 ^ n * distance) ≤ 2 ^ n * 2 ^ s) :
    ∃ corr : Bits n → Bits s → τ,
      (∀ x r, decode (corr x r) = f x) ∧
      (∀ x y, f x = f y → ∀ t,
        (2 ^ n - 1) * fiberCount (sample x) t + fiberCount (corr x) t =
        (2 ^ n - 1) * fiberCount (sample y) t + fiberCount (corr y) t) := by
  classical
  let Class (b : Bool) := {x : Bits n // f x = b}
  have hClass (b : Bool) (nonempty : Nonempty (Class b)) :
      ∃ common : τ → ℕ, ∃ draw : Class b → Bits s → τ,
        (∀ x r, decode (draw x r) = b) ∧
        (∀ x t, (2 ^ n - 1) * fiberCount (sample x.val) t + fiberCount (draw x) t = common t) := by
    let a := Classical.choice nonempty
    let count (x : Class b) := fiberCount (sample x.val)
    have htotal (x : Class b) : ∑ t, count x t = 2 ^ s := by
      change (∑ t, fiberCount (sample x.val) t) = 2 ^ s
      rw [sum_fiberCount, card_bits]
    have hcard : Fintype.card (Class b) ≤ 2 ^ n := by
      rw [← card_bits]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hbudget' : (2 ^ n - 1) * (2 ^ s + Fintype.card (Class b) * distance) ≤
        (2 ^ n - 1 + 1) * 2 ^ s := by
      rw [Nat.sub_add_cancel (show 1 ≤ 2 ^ n from Nat.pow_pos (by decide : 0 < 2))]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _)).trans hbudget
    have hsupp (x : Class b) (t : τ) (ht : decode t ≠ b) : count x t = 0 :=
      (fiberCount_eq_zero_iff _ _).mpr (fun r he => ht (he ▸ (hc x.val r).trans x.property))
    obtain ⟨common, correction, _, hmass, hmixture, hzero⟩ := exactCorrection_of_distance
      count a (2 ^ n - 1) (2 ^ s) distance (fun t => decode t = b) (sample a.val (fun _ => false))
      ((hc _ _).trans a.property) htotal (fun x => hclose x.val a.val (x.property.trans a.property.symm))
      hsupp hbudget'
    choose draw hdraw using fun x => exists_fairSampler (correction x) s (hmass x)
    refine ⟨common, draw, ?_, ?_⟩
    · intro x r
      by_contra hwrong
      have hcz : correction x (draw x r) = 0 := by
        have hz := hmixture x (draw x r)
        rw [hzero _ hwrong] at hz
        omega
      have hnone := (fiberCount_eq_zero_iff _ _).mp ((hdraw x (draw x r)).trans hcz)
      exact hnone r rfl
    · intro x t
      change (2 ^ n - 1) * count x t + fiberCount (draw x) t = common t
      rw [hdraw]
      exact hmixture x t
  choose common draw hdraw hmass using hClass
  let corr (x : Bits n) := draw (f x) ⟨⟨x, rfl⟩⟩ ⟨x, rfl⟩
  have hmass' (x : Bits n) (t : τ) :
      (2 ^ n - 1) * fiberCount (sample x) t + fiberCount (corr x) t =
        common (f x) ⟨⟨x, rfl⟩⟩ t := hmass (f x) _ ⟨x, rfl⟩ t
  refine ⟨corr, fun x r => hdraw (f x) _ ⟨x, rfl⟩ r, ?_⟩
  intro x y hxy t
  rw [hmass', hmass']
  congr

end ExactCompiler

open ExactCompiler in
/-- The exact compiler for fair-bit private simultaneous messages, with the mission's
specified precision and explicit resource bounds. -/
theorem perfectCompiler : HasPerfectCompiler := by
  classical
  intro n f p herror hclose
  cases n with
  | zero =>
    let q : Protocol (Fin 0) := {
      seedBits := 0
      messageBits := fun _ => 0
      encode := fun i => Fin.elim0 i
      decode := fun _ => f (fun _ => false) }
    refine ⟨q, ?_, ?_, ?_, Nat.zero_le _⟩
    · intro x _
      exact congrArg f (Subsingleton.elim _ _)
    · intro x y _ t
      rw [show x = y from Subsingleton.elim _ _]
    · simp [q, Protocol.communication]
  | succ n =>
    obtain ⟨repair, distance, hc, hd, hb⟩ := exists_repairedTape f p herror hclose
    let sample (x : Bits (n + 1)) (r : Bits p.seedBits) := p.transcript x (repair r)
    obtain ⟨corr, hcorr, hmix⟩ := exists_correctionSampler f p.decode sample distance hc hd hb
    let e : Bits (n + 1 + p.seedBits) ≃ Bits (n + 1) × Bits p.seedBits :=
      Fintype.equivOfCardEq (by simp [Fintype.card_prod, pow_add])
    let guess (r : Bits (n + 1 + p.seedBits)) := (e r).1
    let normal (r : Bits (n + 1 + p.seedBits)) (i : Fin (n + 1)) (xi : Bool) :=
      p.encode i xi (repair (e r).2)
    let correction (r : Bits (n + 1 + p.seedBits)) := corr (e r).1 (e r).2
    have hSelected (x : Bits (n + 1)) (r : Bits (n + 1 + p.seedBits)) :
        switchSelected x (guess r) (normal r) (correction r) =
          if (e r).1 = x then corr x (e r).2 else sample x (e r).2 := by
      by_cases h : (e r).1 = x
      · simp [switchSelected, guess, correction, h]
      · simp [switchSelected, guess, normal, sample, h, Ne.symm h]
        rfl
    have hCorrect (x : Bits (n + 1)) (r : Bits (n + 1 + p.seedBits)) :
        p.decode (switchSelected x (guess r) (normal r) (correction r)) = f x := by
      rw [hSelected]
      split
      · exact hcorr _ _
      · exact hc _ _
    have hLaw (x : Bits (n + 1)) (t : (i : Fin (n + 1)) → Bits (p.messageBits i)) :
        fiberCount (fun r => switchSelected x (guess r) (normal r) (correction r)) t =
          (2 ^ (n + 1) - 1) * fiberCount (sample x) t + fiberCount (corr x) t := by
      rw [fiberCount_eq_of_equiv _ (fun r => if r.1 = x then corr x r.2 else sample x r.2) e
        (hSelected x), fiberCount_switch, card_bits]
    obtain ⟨q, hq, hp, hcomm, hseed⟩ := exists_switchProtocol p.messageBits guess normal correction
      p.decode f hCorrect (fun x y hxy t => by rw [hLaw, hLaw]; exact hmix x y hxy t)
    have hpow : (n + 2) ^ 2 ≤ (n + 1 + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hmult := Nat.mul_le_mul_left 4 hpow
    have hcost : 4 * (n + 2) ^ 2 * p.communication ≤
        4 * (n + 1 + 1) ^ 4 * p.communication := Nat.mul_le_mul_right _ hmult
    have hadd : n + 1 + p.seedBits ≤ 4 * (n + 1 + 1) ^ 4 * (p.seedBits + 1) := by
      have hlin : n + 1 + 1 ≤ (n + 1 + 1) ^ 4 := by
        simpa using Nat.pow_le_pow_right (show 0 < n + 1 + 1 by omega) (show 1 ≤ 4 by decide)
      have hcoef : n + 1 + 1 ≤ 4 * (n + 1 + 1) ^ 4 := by omega
      have hpos : 1 ≤ 4 * (n + 1 + 1) ^ 4 := by omega
      rw [Nat.mul_add, Nat.mul_one]
      have hs := Nat.mul_le_mul_right p.seedBits hpos
      omega
    refine ⟨q, hq, hp, ?_, ?_⟩
    · exact hcomm.trans (hcost.trans (Nat.mul_le_mul_left _ (by omega)))
    · have hs := Nat.add_le_add hadd hcost
      calc
        q.seedBits ≤ (n + 1 + p.seedBits) + 4 * (n + 2) ^ 2 * p.communication := hseed
        _ ≤ 4 * (n + 1 + 1) ^ 4 * (p.communication + p.seedBits + 1) := by
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs

end PolynomialPSM
end

namespace PolynomialPSM

/-- Witness from the quadratic compiler, two one-sided calls and perfect repair. -/
theorem explicitCDS :
    ∃ C : ℕ, DisclosureAt C 121550629 := by
  have hdegree : composedDegree (OneSided.degreeBound 16) = 121550629 := by decide
  rw [← hdegree]
  exact ⟨_, cdsAt (composeAt (oneSidedAt DegreeStep.quadraticXorPIR distanceEntropyGap)
    perfectCompiler)⟩

end PolynomialPSM

open PolynomialPSM

/-- Bundling gives length at most C(2n+2)^d. For positive n, absorb the factor
4^d into the coefficient, then allow the extra ε in the campaign's exponent. -/
private theorem campaignBound {d : ℕ} (h : ∃ C : ℕ, DisclosureAt C d) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ g : Bits n → Bits n → Bool, ∃ p : CDSProtocol n n, p.Valid g ∧
        ((p.aliceBits + p.bobBits : ℕ) : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((d : ℝ) + ε) := by
  obtain ⟨K, hK⟩ := h
  intro ε hε
  refine ⟨K * 4 ^ d, ?_⟩
  intro n hn g
  obtain ⟨p, hv, hc, _⟩ := hK n n g
  refine ⟨p, hv, ?_⟩
  have hbits : p.aliceBits + p.bobBits ≤ K * 4 ^ d * n ^ d := by
    calc
      _ ≤ K * (n + n + 2) ^ d := hc
      _ ≤ K * (4 * n) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _ = _ := by rw [mul_pow, Nat.mul_assoc]
  have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ((K * 4 ^ d : ℕ) : ℝ) * (n : ℝ) ^ d := by exact_mod_cast hbits
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hone (le_add_of_nonneg_right hε.le))
        (Nat.cast_nonneg _)

theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ g : Bits n → Bits n → Bool, ∃ p : CDSProtocol n n, p.Valid g ∧
        ((p.aliceBits + p.bobBits : ℕ) : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((121550629 : ℝ) + ε) := by
  have h : ((121550629 : ℕ) : ℝ) = 121550629 := by norm_num
  rw [← h]
  exact campaignBound explicitCDS
