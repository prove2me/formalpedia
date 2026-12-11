-- Prove2me | solution 1 for PolynomialPSM.quadratic_xor_pir
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-10T20:49:45.610261+00:00
-- url     : https://prove2.me/submissions/cf2ba17f-3ba9-4448-94b4-af3f91609c74

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.NormNum

namespace PolynomialPSM

private theorem fiberCount_equiv {α β γ : Type} [Fintype α] (f : α → β) (e : β ≃ γ)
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
theorem polynomialCDS_of_polynomialPSM : HasPolynomialPSM → HasPolynomialCDS := by
  rintro ⟨C, degree, h⟩
  refine ⟨C, degree, ?_⟩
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
theorem quadraticXorPIR_of_steps (steps : HasSteps) : HasQuadraticXorPIR := by
  refine ⟨16, ?_⟩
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

theorem quadraticXorPIR : HasQuadraticXorPIR := quadraticXorPIR_of_steps hasSteps

end PolynomialPSM.DegreeStep

theorem solution : PolynomialPSM.HasQuadraticXorPIR := PolynomialPSM.DegreeStep.quadraticXorPIR
