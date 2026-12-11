-- Prove2me | solution 1 for PolynomialPSM.cds_from_psm
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-10T20:32:40.035745+00:00
-- url     : https://prove2.me/submissions/df368d2a-09cf-4890-9db3-afd8bd841dc7

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace PolynomialPSM

private theorem fiberCount_equiv {α β γ : Type} [Fintype α] (f : α → β) (e : β ≃ γ)
    (t : γ) : fiberCount (fun x => e (f x)) t = fiberCount f (e.symm t) := by
  classical
  unfold fiberCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact e.eq_symm_apply.symm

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

private noncomputable def pack {ι : Type} [Fintype ι] (m : ι → ℕ) :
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

end PolynomialPSM

theorem solution :
    PolynomialPSM.HasPolynomialPSM → PolynomialPSM.HasPolynomialCDS :=
  PolynomialPSM.polynomialCDS_of_polynomialPSM
