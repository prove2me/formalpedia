-- Prove2me | solution 1 for PolynomialPSM.perfect_compiler
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-10T20:32:42.579565+00:00
-- url     : https://prove2.me/submissions/ee3e950d-8b48-4346-91bf-0e0f150cdd5d

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients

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

open scoped BigOperators

namespace PolynomialPSM

/-- The transcript chosen by an equality test against a hidden shared guess. -/
def switchSelected {n : ℕ} {m : Fin n → ℕ} (x guess : Bits n)
    (normal : (i : Fin n) → Bool → Bits (m i)) (correction : (i : Fin n) → Bits (m i)) :
    (i : Fin n) → Bits (m i) := if x = guess then correction else fun i => normal i (x i)

namespace PrivateSwitch

private abbrev indexBits (n : ℕ) : ℕ := (n + 1).log2 + 1
private abbrev modulus (n : ℕ) : ℕ := 2 ^ indexBits n
private abbrev Index (n : ℕ) := ZMod (modulus n)

private instance (n : ℕ) : NeZero (modulus n) := ⟨pow_ne_zero _ (by decide)⟩

private theorem modulus_gt (n : ℕ) : n + 1 < modulus n := Nat.lt_log2_self

private theorem modulus_le (n : ℕ) : modulus n ≤ 2 * (n + 1) := by
  unfold modulus indexBits
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

private def mismatch {n : ℕ} (a b : Bool) : Index n :=
  ((if a = b then 0 else 1 : ℕ) : Index n)

private theorem sum_mismatch_eq_zero {n : ℕ} (x guess : Bits (n + 1)) :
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

private noncomputable def bit : Bool ≃ ZMod 2 := Fintype.equivOfCardEq (by simp [ZMod.card])

variable {n : ℕ}

private abbrev Wire (m : Fin (n + 1) → ℕ) := Σ i, Fin (m i)
private abbrev WireSeed (n : ℕ) := MaskedLookup.Seed (Index n) (ZMod 2) (n + 1)
private abbrev WireView (n : ℕ) := MaskedLookup.View (Index n) (ZMod 2) (n + 1)
private abbrev WireMessage (n : ℕ) := Index n × (Index n → ZMod 2) × ZMod 2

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

theorem solution : PolynomialPSM.HasPerfectCompiler := PolynomialPSM.perfectCompiler
