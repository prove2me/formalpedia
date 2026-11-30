-- Prove2me | solution 1 for SensitivityBlockPacking.symmetric_two_copy
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T21:17:13.172502+00:00
-- url     : https://prove2.me/submissions/1e8b4acf-7caa-4daf-b3ea-6a42f34b094a

import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Mathlib
open scoped Classical

namespace Reach215Harmonic
open OAI.Paper320
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {I : Type} [Fintype I]

structure Packing (f : (I → Bool) → Bool) (W Q : ℕ) where
  blocks : Fin W → Finset I
  nonempty : ∀ k, (blocks k).Nonempty
  changes : ∀ k, f (flip (fun _ => false) (blocks k)) ≠ f (fun _ => false)
  capacity : ∀ i, ((Finset.univ : Finset (Fin W)).filter fun k => i ∈ blocks k).card ≤ Q

def pairGate (low high : (I→Bool) → Bool) (x : Bool×I → Bool) : Bool :=
  (low (fun i => x (false,i)) && high (fun i => x (true,i))) ||
  (high (fun i => x (false,i)) && low (fun i => x (true,i)))

def blocks (side : Bool) (A B : Finset I) : Finset (Bool×I) :=
  ({side} ×ˢ A) ∪ ({!side} ×ˢ B)

omit [Fintype I] in
theorem low_slice (side : Bool) (A B : Finset I) :
    (fun i => flip (fun _ => false) (blocks side A B) (side,i)) =
      flip (fun _ => false) A := by
  funext i
  cases side <;> simp [blocks,OAI.Paper320.flip]

omit [Fintype I] in
theorem high_slice (side : Bool) (A B : Finset I) :
    (fun i => flip (fun _ => false) (blocks side A B) (!side,i)) =
      flip (fun _ => false) B := by
  funext i
  cases side <;> simp [blocks,OAI.Paper320.flip]

noncomputable def combine {L H D : ℕ} {low high : (I→Bool) → Bool}
    (p : Packing low L D) (q : Packing high H D)
    (zlow : low (fun _ => false)=false) (zhigh : high (fun _ => false)=false) :
    Packing (pairGate low high) (2*(L*H)) (D*(L+H)) := by
  classical
  let Z := Bool × (Fin L × Fin H)
  let e : Z ≃ Fin (2*(L*H)) := (Fintype.equivFin Z).trans (finCongr (by simp [Z]))
  let make (z : Z) := blocks z.1 (p.blocks z.2.1) (q.blocks z.2.2)
  refine ⟨fun a => make (e.symm a),?_,?_,?_⟩
  · intro a
    obtain ⟨i,hi⟩ := p.nonempty (e.symm a).2.1
    exact ⟨((e.symm a).1,i),Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hi⟩)⟩
  · intro a
    let u := p.blocks (e.symm a).2.1
    let v := q.blocks (e.symm a).2.2
    have hp : low (flip (fun _ => false) u)=true := by simpa [zlow,u] using p.changes (e.symm a).2.1
    have hq : high (flip (fun _ => false) v)=true := by simpa [zhigh,v] using q.changes (e.symm a).2.2
    change pairGate _ _ (flip (fun _ => false) (blocks (e.symm a).1 u v)) ≠ pairGate _ _ (fun _ => false)
    cases hs : (e.symm a).1
    · have hl := low_slice false u v
      have hh := high_slice false u v
      change (fun i => flip (fun _ => false) (blocks false u v) (true,i)) = _ at hh
      simp only [pairGate,hl,hh,hp,hq,zlow,zhigh]
      simp
    · have hl := low_slice true u v
      have hh := high_slice true u v
      change (fun i => flip (fun _ => false) (blocks true u v) (false,i)) = _ at hh
      simp only [pairGate,hl,hh,hp,hq,zlow,zhigh]
      simp
  · rintro ⟨s,i⟩
    let U := Finset.univ.filter (fun k => i∈p.blocks k)
    let V := Finset.univ.filter (fun k => i∈q.blocks k)
    let A : Finset Z := {s} ×ˢ (U ×ˢ Finset.univ)
    let B : Finset Z := {!s} ×ˢ (Finset.univ ×ˢ V)
    have left : A.card≤D*H := by simpa [A,U,Finset.card_product] using Nat.mul_le_mul_right H (p.capacity i)
    have right : B.card≤L*D := by simpa [B,V,Finset.card_product] using Nat.mul_le_mul_left L (q.capacity i)
    have cap : ((A∪B).map e.toEmbedding).card ≤ D*(L+H) := by
      rw [Finset.card_map,Nat.mul_add,Nat.mul_comm D L,Nat.add_comm]
      exact (Finset.card_union_le A B).trans (Nat.add_le_add left right)
    apply (Finset.card_le_card ?_).trans cap
    intro a ha
    simp only [Finset.mem_filter] at ha
    have mem : (s,i)∈make (e.symm a) := ha.2
    apply Finset.mem_map.mpr
    refine ⟨e.symm a,?_,e.apply_symm_apply _⟩
    rcases Finset.mem_union.mp mem with yes|yes
    · have sx := Finset.mem_singleton.mp (Finset.mem_product.mp yes).1
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr sx.symm,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_product.mp yes).2⟩,Finset.mem_univ _⟩⟩)
    · have sx : s= !(e.symm a).1 := Finset.mem_singleton.mp (Finset.mem_product.mp yes).1
      have sx' : (e.symm a).1= !s := by rw [sx];simp
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr sx',Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_product.mp yes).2⟩⟩⟩)

end
end Reach215Harmonic

theorem solution {I : Type} [Fintype I] (L H D : ℕ)
    (low high : (I → Bool) → Bool) (p : Fin L → Finset I) (q : Fin H → Finset I)
    (zlow : low (fun _ => false) = false) (zhigh : high (fun _ => false) = false)
    (pn : ∀ a, (p a).Nonempty) (qn : ∀ a, (q a).Nonempty)
    (pon : ∀ a, low (OAI.Paper320.flip (fun _ => false) (p a)) = true)
    (qon : ∀ a, high (OAI.Paper320.flip (fun _ => false) (q a)) = true)
    (pc : ∀ i, ((Finset.univ : Finset (Fin L)).filter (fun a => i ∈ p a)).card ≤ D)
    (qc : ∀ i, ((Finset.univ : Finset (Fin H)).filter (fun a => i ∈ q a)).card ≤ D) :
    let gate : (Bool × I → Bool) → Bool := fun x =>
      (low (fun i => x (false,i)) && high (fun i => x (true,i))) ||
      (high (fun i => x (false,i)) && low (fun i => x (true,i)))
    ∃ U : Fin (2*(L*H)) → Finset (Bool × I),
      (∀ a, (U a).Nonempty) ∧
      (∀ a, gate (OAI.Paper320.flip (fun _ => false) (U a)) ≠ gate (fun _ => false)) ∧
      ∀ i, ((Finset.univ : Finset (Fin (2*(L*H)))).filter (fun a => i ∈ U a)).card ≤ D*(L+H) := by
  classical
  let lp : Reach215Harmonic.Packing low L D := ⟨p, pn, fun a => by rw [pon a,zlow]; decide, pc⟩
  let hp : Reach215Harmonic.Packing high H D := ⟨q, qn, fun a => by rw [qon a,zhigh]; decide, qc⟩
  let pack := Reach215Harmonic.combine lp hp zlow zhigh
  refine ⟨pack.blocks,pack.nonempty,pack.changes,?_⟩
  intro i
  convert pack.capacity i using 1 <;> congr 1 <;> ext a <;> simp
