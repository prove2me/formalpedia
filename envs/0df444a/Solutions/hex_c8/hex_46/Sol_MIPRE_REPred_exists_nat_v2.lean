-- Prove2me | solution 1 for MIPRE.REPred.exists_nat_v2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T17:33:30.743324+00:00
-- url     : https://prove2.me/submissions/65594652-66ba-4c3c-816e-d1272910bef0

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

/-!
Small, self-contained computability lemmas for `MIPRE.IsRE`.

The first section uses only Mathlib's computability development and the definitional
unfolding of `IsRE`. The last section records the interface to the mirrored ambient
machine; unlike the first section, its mirrored dependencies currently have `sorryAx`.
-/

namespace MIPRE

open Cost

/-- `IsRE` is definitionally Mathlib recursively-enumerable membership. -/
theorem isRE_iff (L : Set BitStr) : IsRE L ↔ REPred (· ∈ L) := Iff.rfl

/-- Recursive enumerability as the domain of a partial computable bit-string function.
Unlike the ambient-machine version in `REMachine.lean`, this uses no mirrored sorry-tainted
metatheorems. -/
theorem isRE_iff_partrec_dom (L : Set BitStr) :
    IsRE L ↔ ∃ f : BitStr →. Unit, Partrec f ∧ ∀ z, (f z).Dom ↔ z ∈ L := by
  constructor
  · intro hL
    refine ⟨fun z => Part.assert (z ∈ L) fun _ => Part.some (), hL, ?_⟩
    intro z
    simp [Part.dom_iff_mem, Part.mem_assert_iff, exists_prop]
  · rintro ⟨f, hf, hdom⟩
    exact hf.dom_re.of_eq hdom

/-- A computable decider gives a recursively enumerable language. -/
theorem isRE_of_computablePred {L : Set BitStr} (h : ComputablePred (· ∈ L)) : IsRE L :=
  ComputablePred.to_re h

/-- Computable many-one preimages preserve recursive enumerability. -/
theorem IsRE.comp {L : Set BitStr} (hL : IsRE L) {α : Type*} [Primcodable α]
    {f : α → BitStr} (hf : Computable f) : REPred fun x => f x ∈ L :=
  Partrec.comp hL hf

/-- Post's theorem specialized to languages of bit strings. -/
theorem computablePred_of_isRE_and_isRE_compl {L : Set BitStr}
    (hL : IsRE L) (hc : IsRE {z | z ∉ L}) : ComputablePred (· ∈ L) :=
  ComputablePred.computable_iff_re_compl_re'.2 ⟨hL, hc⟩

/-- The empty language is recursively enumerable. -/
theorem isRE_empty : IsRE (∅ : Set BitStr) := by
  apply isRE_of_computablePred
  refine ⟨fun _ => inferInstance, ?_⟩
  simpa using (Computable.const false : Computable (fun _ : BitStr => false))

/-- The universal language is recursively enumerable. -/
theorem isRE_univ : IsRE (Set.univ : Set BitStr) := by
  apply isRE_of_computablePred
  refine ⟨fun _ => inferInstance, ?_⟩
  simpa using (Computable.const true : Computable (fun _ : BitStr => true))

/-- Every singleton bit-string language is recursively enumerable. -/
theorem isRE_singleton (s : BitStr) : IsRE ({s} : Set BitStr) := by
  apply isRE_of_computablePred
  exact (Primrec.eq.comp Primrec.id (Primrec.const s)).computablePred

/-- General recursively-enumerable predicates are closed under union. -/
theorem REPred.union {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨k, hk, hmem⟩ := Partrec.merge hp hq (by
    intro a x _ y _
    exact Subsingleton.elim x y)
  apply hk.dom_re.of_eq
  intro a
  simp only [Part.dom_iff_mem, hmem, Part.mem_assert_iff, Part.mem_some_iff,
    and_true, exists_const, exists_prop]

/-- General recursively-enumerable predicates are closed under intersection. -/
theorem REPred.inter {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by
  let seq : α →. Unit := fun a =>
    (Part.assert (p a) fun _ => Part.some ()).bind
      (fun _ => Part.assert (q a) fun _ => Part.some ())
  have hq' : Partrec₂ (fun (a : α) (_ : Unit) =>
      Part.assert (q a) fun _ => Part.some ()) := by
    exact hq.comp Computable.fst
  have hs : Partrec seq := hp.bind hq'
  apply hs.dom_re.of_eq
  intro a
  simp [seq, Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_assert_iff, exists_prop]

/-- A decidable numeric witness relation has an r.e. existential projection, by unbounded
search. -/
theorem REPred.exists_nat {α : Type*} [Primcodable α] {R : α → ℕ → Prop}
    (hR : ComputablePred fun p : α × ℕ => R p.1 p.2) :
    REPred fun a => ∃ n, R a n := by
  classical
  have hs : Partrec (fun a => Nat.rfind fun n => Part.some (decide (R a n))) :=
    Partrec.rfind hR.decide.partrec
  apply hs.dom_re.of_eq
  intro a
  change (Nat.rfind (show ℕ →. Bool from
    fun n => Part.some (decide (R a n)))).Dom ↔ ∃ n, R a n
  rw [Nat.rfind_dom]
  simp

/-- RE languages are closed under finite unions (binary form). -/
theorem IsRE.union {L K : Set BitStr} (hL : IsRE L) (hK : IsRE K) : IsRE (L ∪ K) := by
  exact REPred.union hL hK

/-- RE languages are closed under finite intersections (binary form). -/
theorem IsRE.inter {L K : Set BitStr} (hL : IsRE L) (hK : IsRE K) : IsRE (L ∩ K) := by
  exact REPred.inter hL hK

/-- Every finite bit-string language is recursively enumerable. -/
theorem isRE_of_finite {L : Set BitStr} (hL : L.Finite) : IsRE L := by
  refine Set.Finite.induction_on (motive := fun S _ => IsRE S) L hL ?_ ?_
  · exact isRE_empty
  · intro s S hs hS ih
    have hu : IsRE ({s} ∪ S) := IsRE.union (isRE_singleton s) ih
    have heq : insert s S = {s} ∪ S := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    rw [heq]
    exact hu

end MIPRE



open MIPRE MIPRE.Cost

theorem solution {α : Type*} [Primcodable α] {R : α → ℕ → Prop}
    (hR : ComputablePred fun p : α × ℕ => R p.1 p.2) : REPred fun a => ∃ n, R a n :=
  MIPRE.REPred.exists_nat hR
