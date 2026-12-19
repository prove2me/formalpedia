-- Prove2me | solution 1 for cert246Data.factorial_moment_pairs_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:30:29.931189+00:00
-- url     : https://prove2.me/submissions/8f87104e-d35b-42b2-8037-2db7fcb7cc36

import Definitions.hex_dd.hex_88.Def_PG246_FactorialMoments
import Theorems.hex_3f.hex_7a.Thm_cert246Data_shared_checks
import Theorems.hex_03.hex_f2.Thm_cert246Data_moment_base_values
import Theorems.hex_45.hex_b9.Thm_cert246Data_all_active_moment_steps
import Theorems.hex_db.hex_6b.Thm_cert246Data_packed_moment_pair_and_bound
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Multiset.Sort

/- PrimeGapsCert.Gap246.Certificate.Fast -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/










/-! # Fast epsilon-enlarged certificates

The definitions in `Explicit.lean` are convenient mathematical specifications, but
`Multiset.embeddings` must not be evaluated for large certificates.  This file first
proves the coordinate-splitting recurrence used by the compressed evaluator, and then provides
the cleared-denominator certificate checked by `Witness.lean`.
-/


open scoped Finset Nat

open Finset

namespace Multiset

variable {k : ℕ}

/-- Permuting coordinates preserves membership in the embedding finset. -/
theorem comp_perm_mem_embeddings_iff (m : Multiset ℕ) (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    (a ∘ σ) ∈ m.embeddings k ↔ a ∈ m.embeddings k := by
  rw [mem_embeddings_iff, mem_embeddings_iff]
  have hp := Equiv.Perm.ofFn_comp_perm σ a
  have heq : (List.ofFn (a ∘ σ) : Multiset ℕ) = (List.ofFn a : Multiset ℕ) := Quot.sound hp
  rw [heq]

/-- Splitting off the zeroth coordinate of an embedding removes its value from the signature.
The hypothesis is the normal form used by the certificate signatures. -/
theorem cons_mem_embeddings_iff {m : Multiset ℕ} (hm : 0 ∉ m) (r : ℕ)
    (A : Fin k → ℕ) :
    Fin.cons r A ∈ m.embeddings (k + 1) ↔
      r ∈ insert 0 m.toFinset ∧ A ∈ (m.erase r).embeddings k := by
  rw [mem_embeddings_iff, mem_embeddings_iff, List.ofFn_cons]
  change (r ::ₘ (List.ofFn A : Multiset ℕ)).filter (· ≠ 0) = m.filter (· ≠ 0) ↔ _
  have hmfilter : m.filter (· ≠ 0) = m := Multiset.filter_eq_self.mpr fun x hx ↦ by
    exact ne_of_mem_of_not_mem hx hm
  by_cases hr : r = 0
  · subst r
    simp [hm, hmfilter]
  · rw [hmfilter]
    have herasefilter : (m.erase r).filter (· ≠ 0) = m.erase r :=
      Multiset.filter_eq_self.mpr fun x hx ↦
        ne_of_mem_of_not_mem (Multiset.mem_of_mem_erase hx) hm
    simp only [hr, mem_insert, mem_toFinset, false_or, herasefilter]
    have hfilter : (r ::ₘ (List.ofFn A : Multiset ℕ)).filter (· ≠ 0) =
        r ::ₘ (List.ofFn A : Multiset ℕ).filter (· ≠ 0) :=
      filter_cons_of_pos (p := fun x : ℕ ↦ x ≠ 0) _ hr
    constructor
    · intro h
      rw [hfilter] at h
      have hrm : r ∈ m := h ▸ by simp
      refine ⟨hrm, ?_⟩
      have hc := congrArg (Multiset.erase · r) h
      simpa [erase_cons_head] using hc
    · rintro ⟨hrm, h⟩
      rw [hfilter, h, cons_erase hrm]

end Multiset

namespace PrimeGaps

variable {k : ℕ}

/-- The part of a factorial moment in which coordinate `i` of the first embedding is `x`. -/
def coordContribution (k x : ℕ) (α β : Multiset ℕ) (i : Fin k) : ℕ :=
  ∑ A ∈ α.embeddings k, ∑ B ∈ β.embeddings k,
    if A i = x then ∏ j : Fin k, (A j + B j)! else 0

/-- Every coordinate makes the same contribution to a symmetric factorial moment. -/
theorem coordContribution_eq_zero (x : ℕ) (α β : Multiset ℕ) (i : Fin (k + 1)) :
    coordContribution (k + 1) x α β i = coordContribution (k + 1) x α β 0 := by
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
  have hσ0 : σ 0 = i := by simp [σ]
  rw [coordContribution, coordContribution]
  apply sum_bij (fun A _ ↦ A ∘ σ)
  · intro A hA
    exact (Multiset.comp_perm_mem_embeddings_iff α A σ).2 hA
  · intro A₁ hA₁ A₂ hA₂ h
    funext j
    have := congrFun h (σ.symm j)
    simpa using this
  · intro A hA
    refine ⟨A ∘ σ, (Multiset.comp_perm_mem_embeddings_iff α A σ).2 hA, ?_⟩
    funext j
    simp [σ]
  · intro A hA
    apply sum_bij (fun B _ ↦ B ∘ σ)
    · intro B hB
      exact (Multiset.comp_perm_mem_embeddings_iff β B σ).2 hB
    · intro B₁ hB₁ B₂ hB₂ h
      funext j
      have := congrFun h (σ.symm j)
      simpa using this
    · intro B hB
      refine ⟨B ∘ σ, (Multiset.comp_perm_mem_embeddings_iff β B σ).2 hB, ?_⟩
      funext j
      simp [σ]
    · intro B hB
      simp only [Function.comp_apply, hσ0]
      split
      · exact (Equiv.prod_comp (σ : Fin (k + 1) ≃ Fin (k + 1))
          (fun j ↦ (A j + B j)!)).symm
      · rfl

/-- In an embedding, the multiplicity of a nonzero exponent is the number of coordinates carrying
that exponent. -/
theorem count_eq_card_coord {α : Multiset ℕ} (hα : 0 ∉ α)
    {A : Fin k → ℕ} (hA : A ∈ α.embeddings k) {x : ℕ} (hx : x ≠ 0) :
    α.count x = #(univ.filter fun i ↦ A i = x) := by
  rw [Multiset.mem_embeddings_iff] at hA
  have hfα : α.filter (· ≠ 0) = α :=
    Multiset.filter_eq_self.mpr fun y hy ↦ ne_of_mem_of_not_mem hy hα
  rw [hfα] at hA
  have hc := congrArg (Multiset.count x) hA
  rw [Multiset.count_filter_of_pos (p := fun y : ℕ ↦ y ≠ 0) (a := x) hx] at hc
  rw [← hc, Multiset.count_eq_card_filter_eq]
  change (List.filter (fun b ↦ decide (x = b)) (List.ofFn A)).length =
    (List.filter (fun i ↦ decide (A i = x)) (List.finRange k)).length
  rw [List.ofFn_eq_map, List.filter_map]
  simp [Function.comp_def, eq_comm]

/-- Multiplying by the exponent multiplicity marks one coordinate carrying that exponent. -/
theorem count_mul_facMomentNat {α β : Multiset ℕ} (hα : 0 ∉ α) {x : ℕ} (hx : x ≠ 0) :
    α.count x * facMomentNat (k + 1) α β =
      ∑ i : Fin (k + 1), coordContribution (k + 1) x α β i := by
  rw [facMomentNat, mul_sum]
  simp only [coordContribution]
  rw [sum_comm]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [count_eq_card_coord hα hA hx]
  let W := ∏ i : Fin (k + 1), (A i + B i)!
  change #(univ.filter fun i ↦ A i = x) * W = ∑ i, if A i = x then W else 0
  calc
    #(univ.filter fun i ↦ A i = x) * W =
        ∑ _ ∈ univ.filter (fun i ↦ A i = x), W := by
      symm
      exact Finset.sum_const_nat fun _ _ ↦ rfl
    _ = ∑ i, if A i = x then W else 0 :=
      Finset.sum_filter (fun i ↦ A i = x) (fun _ ↦ W)

/-- Summing the marked contribution over the coordinates multiplies the zeroth-coordinate
contribution by the number of variables. -/
theorem sum_coordContribution (x : ℕ) (α β : Multiset ℕ) :
    (∑ i : Fin (k + 1), coordContribution (k + 1) x α β i) =
      (k + 1) * coordContribution (k + 1) x α β 0 := by
  simp_rw [coordContribution_eq_zero]
  simp

/-- A sum over embeddings splits into the possible value of its zeroth coordinate. -/
theorem sum_embeddings_succ {m : Multiset ℕ} (hm : 0 ∉ m) (f : (Fin (k + 1) → ℕ) → ℕ) :
    ∑ A ∈ m.embeddings (k + 1), f A =
      ∑ r ∈ insert 0 m.toFinset, ∑ A ∈ (m.erase r).embeddings k, f (Fin.cons r A) := by
  let E := m.embeddings (k + 1)
  let R := insert 0 m.toFinset
  have hmaps : ∀ A ∈ E, A 0 ∈ R := by
    intro A hA
    exact ((Multiset.cons_mem_embeddings_iff hm (A 0) (fun i ↦ A i.succ)).mp <|
      Fin.cons_self_tail A ▸ hA).1
  have hfilt : E.filter (fun A ↦ A 0 ∈ R) = E := filter_eq_self.mpr hmaps
  change (∑ A ∈ E, f A) = ∑ r ∈ R, ∑ A ∈ (m.erase r).embeddings k, f (Fin.cons r A)
  rw [← hfilt, ← Finset.sum_fiberwise_eq_sum_filter E R (fun A ↦ A 0) f]
  dsimp only [R, E]
  refine sum_congr rfl fun r hr ↦ ?_
  apply sum_bij (fun A _ ↦ fun i ↦ A i.succ)
  · intro A hA
    rw [Finset.mem_filter] at hA
    have heq : Fin.cons r (fun i ↦ A i.succ) = A := by
      rw [← hA.2]
      exact Fin.cons_self_tail A
    exact (Multiset.cons_mem_embeddings_iff hm r (fun i ↦ A i.succ)).mp (heq ▸ hA.1) |>.2
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [Finset.mem_filter] at hA₁ hA₂
    funext i
    refine Fin.cases ?_ (congrFun heq) i
    exact hA₁.2.trans hA₂.2.symm
  · intro A hA
    refine ⟨Fin.cons r A, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨(Multiset.cons_mem_embeddings_iff hm r A).mpr ⟨hr, hA⟩, Fin.cons_zero _ _⟩
  · intro A hA
    rw [Finset.mem_filter] at hA
    rw [← hA.2]
    exact congrArg f (Fin.cons_self_tail A).symm

/-- The zeroth-coordinate contribution is a sum over the distinct exponent placed in the second
embedding at that coordinate. -/
theorem coordContribution_zero {α β : Multiset ℕ} (hα : 0 ∉ α) (hβ : 0 ∉ β)
    {x : ℕ} (hxα : x ∈ α) :
    coordContribution (k + 1) x α β 0 =
      ∑ s ∈ insert 0 β.toFinset, (x + s)! * facMomentNat k (α.erase x) (β.erase s) := by
  rw [coordContribution, sum_embeddings_succ hα, sum_eq_single x]
  · simp only [Fin.cons_zero, if_pos, facMomentNat]
    simp_rw [sum_embeddings_succ hβ]
    rw [sum_comm]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun B hB ↦ ?_
    rw [Fin.prod_univ_succ]
    rfl
  · intro r hr hrx
    simp [hrx]
  · simp [hxα]

/-- Marking one occurrence of `x` gives a recurrence with no zero-coordinate branch.  This is the
recurrence used by the compressed evaluator. -/
theorem facMomentNat_marked {α β : Multiset ℕ} (hα : 0 ∉ α) (hβ : 0 ∉ β)
    {x : ℕ} (hxα : x ∈ α) :
    α.count x * facMomentNat (k + 1) α β =
      (k + 1) * ∑ s ∈ insert 0 β.toFinset,
        (x + s)! * facMomentNat k (α.erase x) (β.erase s) := by
  have hx : x ≠ 0 := ne_of_mem_of_not_mem hxα hα
  rw [count_mul_facMomentNat hα hx, sum_coordContribution,
    coordContribution_zero hα hβ hxα]

/-- The integral factorial moment is symmetric in its two signatures. -/
theorem facMomentNat_comm (k : ℕ) (α β : Multiset ℕ) :
    facMomentNat k α β = facMomentNat k β α := by
  rw [facMomentNat, facMomentNat, sum_comm]
  refine sum_congr rfl fun B hB ↦ ?_
  refine sum_congr rfl fun A hA ↦ ?_
  apply Fintype.prod_congr
  intro i
  rw [add_comm]


theorem facMomentNat_zero (α β : Multiset ℕ) (hα : 0 ∉ α) (hβ : 0 ∉ β) :
    facMomentNat 0 α β = if α = 0 ∧ β = 0 then 1 else 0 := by
  have hfα : α.filter (· ≠ 0) = α :=
    Multiset.filter_eq_self.mpr fun x hx ↦ ne_of_mem_of_not_mem hx hα
  have hfβ : β.filter (· ≠ 0) = β :=
    Multiset.filter_eq_self.mpr fun x hx ↦ ne_of_mem_of_not_mem hx hβ
  by_cases ha : α = 0
  · subst α
    by_cases hb : β = 0
    · subst β
      simp [facMomentNat, Multiset.embeddings]
    · have hb' : 0 ≠ β := fun h ↦ hb h.symm
      simp [facMomentNat, Multiset.embeddings, hfβ, hb, hb']
  · have ha' : 0 ≠ α := fun h ↦ ha h.symm
    by_cases hb : β = 0
    · subst β
      simp [facMomentNat, Multiset.embeddings, hfα, ha, ha']
    · have hb' : 0 ≠ β := fun h ↦ hb h.symm
      simp [facMomentNat, Multiset.embeddings, hfα, hfβ, ha, hb, ha', hb']

/-- The integral factorial moment obeys the coordinate-splitting recurrence. -/
theorem facMomentNat_succ {α β : Multiset ℕ} (hα : 0 ∉ α) (hβ : 0 ∉ β) :
    facMomentNat (k + 1) α β = ∑ r ∈ insert 0 α.toFinset, ∑ s ∈ insert 0 β.toFinset,
      (r + s)! * facMomentNat k (α.erase r) (β.erase s) := by
  rw [facMomentNat, sum_embeddings_succ hα]
  refine sum_congr rfl fun r hr ↦ ?_
  simp_rw [sum_embeddings_succ hβ]
  simp only [facMomentNat]
  rw [sum_comm]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [Fin.prod_univ_succ]
  rfl

/-- The factorial moment of two empty signatures is one. -/
@[simp] theorem facMomentNat_empty (k : ℕ) : facMomentNat k 0 0 = 1 := by
  induction k with
  | zero => rw [facMomentNat_zero] <;> simp
  | succ k ih => rw [facMomentNat_succ] <;> simp [ih]


end PrimeGaps
end

/- PrimeGapsCert.Gap246.Sums -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-! # Range sums with an offset index

The scan-soundness proofs of the certificate all peel one term off a range sum whose
index is offset by a running cursor. `sum_range_head` is that step, stated once for an
arbitrary additive commutative monoid.
-/


namespace PrimeGaps.Gap246

/-- Peel the first term off a range sum whose index is offset by a cursor.

This is `Finset.sum_range_succ'` reindexed so the peeled term keeps the running-cursor shape. -/
theorem sum_range_head {M : Type*} [AddCommMonoid M] (value : ℕ → M) (cursor count : ℕ) :
    ∑ offset ∈ Finset.range (count + 1), value (cursor + offset) =
      value cursor + ∑ offset ∈ Finset.range count, value (cursor + 1 + offset) := by
  rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun offset _ ↦ by
    rw [Nat.add_assoc, Nat.add_comm 1 offset])

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.Direct.StepEntryH -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/










/-! # The hoisted ladder step entry

The value one row of `cert246Kernel.stepCheck` compares against the output tree, as a double sum
over the erase slots. `rowVal` names that value: the outer erase slots `0–3` of the column
against all five slots of the row, plus the outer identity slot against the row's slots
`0–3`. `stepEntryH_walk` identifies the outer walk of `cert246Kernel.stepEntryH` with the
sum over the column's used slots.

The two facts the row bodies rest on are `SlotId` (slot `4` is the identity slot) and
`SlotPrefix` (the used flags of slots `0–3` are a prefix); `cert246Kernel.dataCheck` establishes
both.
-/


namespace PrimeGaps.Gap246

open cert246Kernel
open cert246Data (slotField slotUsed slotPart2 slotTarget triIdx)

section stepEntryH

/-! ### The erase-slot facts the row bodies rest on -/

/-- The identity erase slot of signature `g`: slot `4` is used, carries halved erased part
`0` and targets `g` itself. -/
structure SlotId (eraseEnc g : ℕ) : Prop where
  used : slotUsed (slotField eraseEnc g 4) = true
  part2 : slotPart2 (slotField eraseEnc g 4) = 0
  tgt : slotTarget (slotField eraseEnc g 4) = g

/-- The used flags of the erase slots `0–3` of signature `g` form a prefix. -/
def SlotPrefix (eraseEnc g : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < 4 → slotUsed (slotField eraseEnc g j) = true →
    slotUsed (slotField eraseEnc g i) = true

/-- Past an unused erase slot every later slot of `0–3` is unused. -/
theorem SlotPrefix.unused {eraseEnc g : ℕ} (h : SlotPrefix eraseEnc g) {i j : ℕ}
    (hij : i ≤ j) (hj : j < 4) (hi : slotUsed (slotField eraseEnc g i) = false) :
    slotUsed (slotField eraseEnc g j) = false := by grind [SlotPrefix]

/-! ### The value of one row entry -/

/-- The gated slot sum of row `t` against an outer slot with halved erased part `p` and
target `g`. -/
noncomputable def innerSum (csI pmI wI maskI fmask eraseEnc factT : ℕ)
    (tIn : Lean.RArray ℕ) (t p g : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 5,
    if slotUsed (slotField eraseEnc t j) = true then
      factAt fmask factT (Nat.shiftLeft (p + slotPart2 (slotField eraseEnc t j)) 1) *
        treeAt csI pmI wI maskI tIn (triIdx g (slotTarget (slotField eraseEnc t j)))
    else 0

/-- The part of the ladder entry at `(s, t)` the row body computes: the outer erase slots
`0–3` of `s` against all five slots of row `t`, and the outer identity slot against the
row's slots `0–3`. -/
noncomputable def rowVal (csI pmI wI maskI fmask eraseEnc factT : ℕ)
    (tIn : Lean.RArray ℕ) (t s : ℕ) : ℕ :=
  (∑ j ∈ Finset.range 4,
    if slotUsed (slotField eraseEnc s j) = true then
      innerSum csI pmI wI maskI fmask eraseEnc factT tIn t
        (slotPart2 (slotField eraseEnc s j)) (slotTarget (slotField eraseEnc s j))
    else 0) +
    ∑ j ∈ Finset.range 4,
      if slotUsed (slotField eraseEnc t j) = true then
        factAt fmask factT (Nat.shiftLeft (slotPart2 (slotField eraseEnc t j)) 1) *
          treeAt csI pmI wI maskI tIn (triIdx s (slotTarget (slotField eraseEnc t j)))
      else 0

/-- The identity slot of row `t` contributes the level-`k` entry at the outer slot's target
and `t`. -/
theorem innerSum_eq {csI pmI wI maskI fmask eraseEnc factT : ℕ} {tIn : Lean.RArray ℕ}
    {t : ℕ} (hidT : SlotId eraseEnc t) (p g : ℕ) :
    innerSum csI pmI wI maskI fmask eraseEnc factT tIn t p g =
      (∑ j ∈ Finset.range 4,
        if slotUsed (slotField eraseEnc t j) = true then
          factAt fmask factT (Nat.shiftLeft (p + slotPart2 (slotField eraseEnc t j)) 1) *
            treeAt csI pmI wI maskI tIn (triIdx g (slotTarget (slotField eraseEnc t j)))
        else 0) +
      factAt fmask factT (Nat.shiftLeft p 1) * treeAt csI pmI wI maskI tIn (triIdx g t) := by
  simp [innerSum, Finset.sum_range_succ, hidT.used, hidT.part2, hidT.tgt]

/-! ### The outer erase-slot walk -/

/-- The outer walk of `cert246Kernel.stepEntryH` accumulates its per-slot value over the used
erase slots `0–3` of `s` and hands the total to the identity body. -/
theorem stepEntryH_walk {eraseEnc s : ℕ} {inner : ℕ → ℕ → ℕ → ℕ}
    {innerId : ℕ → ℕ → ℕ}
    {V : ℕ → ℕ → ℕ} (hinner : ∀ p g acc, inner p g acc = acc + V p g)
    (hpre : SlotPrefix eraseEnc s) :
    stepEntryH eraseEnc inner innerId s =
      innerId s
        (∑ j ∈ Finset.range 4,
          if slotUsed (slotField eraseEnc s j) = true then
            V (slotPart2 (slotField eraseEnc s j)) (slotTarget (slotField eraseEnc s j))
          else 0) := by
  rcases h0 : slotUsed (slotField eraseEnc s 0) with _ | _
  · simp [stepEntryH, Finset.sum_range_succ, fun j (hj : j < 4) => hpre.unused j.zero_le hj h0]
  · rcases h1 : slotUsed (slotField eraseEnc s 1) with _ | _
    · simp [stepEntryH, Finset.sum_range_succ, h0, hinner,
        fun j (h : 1 ≤ j) (hj : j < 4) => hpre.unused h hj h1]
    · rcases h2 : slotUsed (slotField eraseEnc s 2) with _ | _
      · simp [stepEntryH, Finset.sum_range_succ, h0, h1, h2, hinner,
          hpre.unused (i := 2) (j := 3) (by omega) (by omega) h2]
      · rcases h3 : slotUsed (slotField eraseEnc s 3) with _ | _ <;>
          simp [stepEntryH, Finset.sum_range_succ, h0, h1, h2, h3, hinner]

/-! ### The unhoisted slot recurrence -/

private theorem sumScan_sound (f : ℕ → ℕ → ℕ) (v : ℕ → ℕ)
    (hf : ∀ j a, f j a = a + v j) :
    ∀ count j accumulator,
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ a ↦ a)
        (fun _ ih j' a ↦ ih (Nat.succ j') (f j' a))
        count j accumulator = accumulator + ∑ i ∈ Finset.range count, v (j + i)
  | 0, j, accumulator => by simp
  | count + 1, j, accumulator => by
    dsimp only
    rw [sumScan_sound f v hf count (Nat.succ j) (f j accumulator), hf j accumulator,
      sum_range_head v j count]
    simp only [Nat.succ_eq_add_one]
    omega

private theorem gateScan_sound (used : ℕ → Bool) (value : ℕ → ℕ)
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ j a, f j a = Bool.rec a (Nat.add a (value j)) (used j)) (n a : ℕ) :
    Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
      (fun _ accumulator ↦ accumulator)
      (fun _ ih j' accumulator ↦ ih (Nat.succ j') (f j' accumulator))
      n 0 a = a + ∑ i ∈ Finset.range n, if used i = true then value i else 0 :=
  (sumScan_sound f (fun i ↦ if used i = true then value i else 0)
    (fun j accumulator ↦ by
      rcases hu : used j with _ | _ <;> simp [hf, hu]) n 0 a).trans (by simp)

/-- The direct slot walk is the double sum over the five erase descriptors of each signature. -/
theorem stepEntry_eq (csI pmI wI maskI fmask eraseEnc factT : ℕ)
    (tIn : Lean.RArray ℕ) (s t : ℕ) :
    stepEntry csI pmI wI maskI fmask eraseEnc factT tIn s t =
      ∑ j₁ ∈ Finset.range 5,
        (if slotUsed (slotField eraseEnc s j₁) = true then
          ∑ j₂ ∈ Finset.range 5,
            (if slotUsed (slotField eraseEnc t j₂) = true then
              factAt fmask factT
                (Nat.shiftLeft
                  (slotPart2 (slotField eraseEnc s j₁) +
                    slotPart2 (slotField eraseEnc t j₂)) 1) *
                treeAt csI pmI wI maskI tIn
                  (triIdx (slotTarget (slotField eraseEnc s j₁))
                    (slotTarget (slotField eraseEnc t j₂)))
            else 0)
        else 0) := by
  have inner : ∀ n p₁ g₁ a : ℕ,
      (Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator ↦ accumulator)
        (fun _ ih₂ j₂ accumulator ↦
          ih₂ (Nat.succ j₂)
            ((fun f₂ ↦
              Bool.rec accumulator
                (Nat.add accumulator
                  (Nat.mul
                    (factAt fmask factT
                      (Nat.shiftLeft (Nat.add p₁ (slotPart2 f₂)) 1))
                    (treeAt csI pmI wI maskI tIn (triIdx g₁ (slotTarget f₂)))))
                (slotUsed f₂))
              (slotField eraseEnc t j₂)))
        n 0 a : ℕ) =
      a + ∑ j₂ ∈ Finset.range n,
        (if slotUsed (slotField eraseEnc t j₂) = true then
          factAt fmask factT
            (Nat.shiftLeft (p₁ + slotPart2 (slotField eraseEnc t j₂)) 1) *
            treeAt csI pmI wI maskI tIn (triIdx g₁ (slotTarget (slotField eraseEnc t j₂)))
        else 0) := fun n p₁ g₁ a ↦ gateScan_sound _ _ _ (fun _ _ ↦ rfl) n a
  unfold stepEntry
  generalize hn : (nat_lit 5 : ℕ) = n
  refine (gateScan_sound (fun j₁ ↦ slotUsed (slotField eraseEnc s j₁))
    (fun j₁ ↦
      ∑ j₂ ∈ Finset.range n,
        (if slotUsed (slotField eraseEnc t j₂) = true then
          factAt fmask factT
            (Nat.shiftLeft
              (slotPart2 (slotField eraseEnc s j₁) +
                slotPart2 (slotField eraseEnc t j₂)) 1) *
            treeAt csI pmI wI maskI tIn
              (triIdx (slotTarget (slotField eraseEnc s j₁))
                (slotTarget (slotField eraseEnc t j₂)))
        else 0)) _ ?_ n 0).trans ?_
  · intro j accumulator
    rcases hu : slotUsed (slotField eraseEnc s j) with _ | _
    · simp [hu]
    · simp only [hu]
      exact inner n _ _ accumulator
  · subst hn
    simp

end stepEntryH

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.Direct.DataCheckSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Soundness of the certificate data-table check

Characterizes the kernel fold `cert246Kernel.dataCheck`. `dataCheck_sig_sound` extracts, for every
signature row below `S`, the nibble ordering facts and the erase-slot facts (`RowFacts`),
indexing the used slots by `distinctCount`, the number of distinct-value starts among the
nibble positions. `dataCheck_label_sound` extracts, for every label below `n`, the
signature-index bound, the slack bound, and the identification of the label's `u` field
with twice the nibble sum of its signature. -/


open Finset

namespace PrimeGaps.Gap246

section dataCheckSound

open cert246Kernel
open cert246Data (sigField sigCount sigNib eraseAt slotField slotUsed slotPart2 slotTarget
  labelField labelA labelSignature labelDegree labelSign)

/-! ### Boolean and bitwise destructuring helpers -/

private theorem bool_rec_true {f t c : Bool} (h : (Bool.rec f t c : Bool) = true) :
    (c = true ∧ t = true) ∨ (c = false ∧ f = true) := by cases c <;> simp_all

private theorem bool_rec_false_true {t c : Bool} (h : (Bool.rec false t c : Bool) = true) :
    c = true ∧ t = true := by cases c <;> simp_all

private theorem land_mask16 (x : ℕ) : Nat.land x 65535 = x % 2 ^ 16 :=
  Nat.and_two_pow_sub_one_eq_mod x 16

private theorem shiftRight_pow_DataCheckSound (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

/-- Extend a property known from cursor `t + 1` onwards to the cursor `t` itself. -/
private theorem forall_of_succ {Q : ℕ → Prop} {t fuel : ℕ} (h0 : Q t)
    (ih : ∀ p, t + 1 ≤ p → p < t + 1 + fuel → Q p) :
    ∀ p, t ≤ p → p < t + (fuel + 1) → Q p := by grind

/-! ### Spec-side counting of distinct nibble values -/

/-- The number of positions `q < p` at which the nibble sequence of `enc` starts a new
distinct value: position `0`, or a nibble differing from its predecessor. -/
noncomputable def distinctCount (enc : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
    distinctCount enc p + if p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1) then 1 else 0

/-- Erase slot `j` of row `g` matches nibble position `p` of the signature field `enc`:
used, carrying halved part `sigNib enc p`, and targeting an in-range signature whose field
is `enc` with position `p` erased. -/
structure SlotMatch (S sigEnc eraseEnc g enc j p : ℕ) : Prop where
  used : slotUsed (slotField eraseEnc g j) = true
  part2 : slotPart2 (slotField eraseEnc g j) = sigNib enc p
  tgt_lt : slotTarget (slotField eraseEnc g j) < S
  tgt_field : sigField sigEnc (slotTarget (slotField eraseEnc g j)) = eraseAt enc p

/-- The facts `cert246Kernel.dataCheck` establishes for signature row `g` with field `enc` and
part count `m`: a bounded part count, positive ascending nibbles below `m` and zero nibbles
from `m` to `maxNib`, the identity slot at `4`, and the erase slot `distinctCount enc p`
matching each distinct-value start `p`, the slots above `distinctCount enc m` being zero. -/
structure RowFacts (S maxNib sigEnc eraseEnc g enc m : ℕ) : Prop where
  count_le : m ≤ maxNib
  nib_pos : ∀ p < m, 0 < sigNib enc p
  nib_mono : ∀ p < m, 0 < p → sigNib enc (p - 1) ≤ sigNib enc p
  nib_zero : ∀ p, m ≤ p → p < maxNib → sigNib enc p = 0
  slot_id : slotField eraseEnc g 4 = Nat.succ (Nat.shiftLeft g 5)
  distinct_le : distinctCount enc m ≤ 4
  slot_zero : ∀ j, distinctCount enc m ≤ j → j < 4 → slotField eraseEnc g j = 0
  slot_match : ∀ p < m, (p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1)) →
    SlotMatch S sigEnc eraseEnc g enc (distinctCount enc p) p

/-! ### The fold, with fuel and state generalized -/

/-- The label loop of `dataCheck`, with the fuel and cursor generalized. -/
private noncomputable def labelFold (S aBound labelEnc uT : ℕ) (fuel i : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => true)
    (fun _ ihL i =>
      (fun fL =>
        Bool.rec (motive := fun _ => Bool) false
          (ihL (Nat.succ i))
          (Bool.and'
            (Bool.and' (Nat.blt (labelSignature fL) S)
              (Nat.beq (labelDegree fL)
                (Nat.land
                  (Nat.shiftRight uT (Nat.shiftLeft (labelSignature fL) (nat_lit 4)))
                  (nat_lit 65535))))
            (Nat.ble (Nat.add (labelA fL) (labelDegree fL)) aBound)))
        (labelField labelEnc i))
    fuel i

/-- The trailing-slot scan of `dataCheck`, with the continuation abstracted. -/
private noncomputable def trailFold (eraseEnc g : ℕ) (c : Bool) (fuel j : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => c)
    (fun _ ihJ j =>
      Bool.rec (motive := fun _ => Bool) false
        (ihJ (Nat.succ j))
        (Nat.beq (slotField eraseEnc g j) (nat_lit 0)))
    fuel j

/-- The nibble walk of `dataCheck` for row `g`, with the base continuation abstracted. -/
private noncomputable def walkFold (S sigEnc eraseEnc g enc m : ℕ) (B : ℕ → ℕ → Bool)
    (fuel t prev jSlot usum : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ jSlot usum => B jSlot usum)
    (fun _ ihT t prev jSlot usum =>
      (fun nib =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (ihT (Nat.succ t) prev jSlot usum)
            (Nat.beq nib (nat_lit 0)))
          (Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool)
              (ihT (Nat.succ t) nib jSlot (Nat.add usum nib))
              ((fun fS =>
                Bool.rec (motive := fun _ => Bool) false
                  (ihT (Nat.succ t) nib (Nat.succ jSlot) (Nat.add usum nib))
                  (Bool.and'
                    (Bool.and' (slotUsed fS) (Nat.beq (slotPart2 fS) nib))
                    (Bool.and' (Nat.blt (slotTarget fS) S)
                      (Nat.beq (sigField sigEnc (slotTarget fS))
                        (eraseAt enc t)))))
                (slotField eraseEnc g jSlot))
              (Bool.or' (Nat.beq t (nat_lit 0))
                (Bool.not' (Nat.beq nib prev))))
            (Bool.and' (Nat.blt (nat_lit 0) nib) (Nat.ble prev nib)))
          (Nat.blt t m))
        (sigNib enc t))
    fuel t prev jSlot usum

/-- The signature loop of `dataCheck`, with the fuel and state generalized. -/
private noncomputable def outerFold (S n maxNib aBound sigEnc eraseEnc labelEnc : ℕ)
    (fuel s uT : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ uT => labelFold S aBound labelEnc uT n (nat_lit 0))
    (fun _ ihS s uT =>
      Bool.rec (motive := fun _ => Bool) false
        (walkFold S sigEnc eraseEnc s (sigField sigEnc s) (sigCount (sigField sigEnc s))
          (fun jSlot usum =>
            trailFold eraseEnc s
              (Bool.rec (motive := fun _ => Bool) false
                (ihS (Nat.succ s)
                  (Nat.add uT
                    (Nat.shiftLeft (Nat.shiftLeft usum (nat_lit 1))
                      (Nat.shiftLeft s (nat_lit 4)))))
                (Bool.and' (Nat.ble jSlot (nat_lit 4))
                  (Nat.beq (slotField eraseEnc s (nat_lit 4))
                    (Nat.succ (Nat.shiftLeft s (nat_lit 5))))))
              (Nat.sub (nat_lit 4) jSlot) jSlot)
          maxNib (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))
        (Nat.ble (sigCount (sigField sigEnc s)) maxNib))
    fuel s uT

/-! ### Definitional unfolding equations -/

private theorem dataCheck_eq_outerFold (S n maxNib aBound sigEnc eraseEnc labelEnc : ℕ) :
    dataCheck S n maxNib aBound sigEnc eraseEnc labelEnc =
      outerFold S n maxNib aBound sigEnc eraseEnc labelEnc S 0 0 := rfl

private theorem labelFold_succ (S aBound labelEnc uT fuel i : ℕ) :
    labelFold S aBound labelEnc uT (fuel + 1) i =
      Bool.rec (motive := fun _ => Bool) false
        (labelFold S aBound labelEnc uT fuel (i + 1))
        (Bool.and'
          (Bool.and' (Nat.blt (labelSignature (labelField labelEnc i)) S)
            (Nat.beq (labelDegree (labelField labelEnc i))
              (Nat.land
                (Nat.shiftRight uT (Nat.shiftLeft (labelSignature (labelField labelEnc i)) 4))
                65535)))
          (Nat.ble (labelA (labelField labelEnc i) + labelDegree (labelField labelEnc i))
            aBound)) := rfl

private theorem trailFold_succ (eraseEnc g : ℕ) (c : Bool) (fuel j : ℕ) :
    trailFold eraseEnc g c (fuel + 1) j =
      Bool.rec (motive := fun _ => Bool) false
        (trailFold eraseEnc g c fuel (j + 1))
        (Nat.beq (slotField eraseEnc g j) 0) := rfl

private theorem walkFold_succ (S sigEnc eraseEnc g enc m : ℕ) (B : ℕ → ℕ → Bool)
    (fuel t prev jSlot usum : ℕ) :
    walkFold S sigEnc eraseEnc g enc m B (fuel + 1) t prev jSlot usum =
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (walkFold S sigEnc eraseEnc g enc m B fuel (t + 1) prev jSlot usum)
          (Nat.beq (sigNib enc t) 0))
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool)
            (walkFold S sigEnc eraseEnc g enc m B fuel (t + 1) (sigNib enc t) jSlot
              (usum + sigNib enc t))
            (Bool.rec (motive := fun _ => Bool) false
              (walkFold S sigEnc eraseEnc g enc m B fuel (t + 1) (sigNib enc t) (jSlot + 1)
                (usum + sigNib enc t))
              (Bool.and'
                (Bool.and' (slotUsed (slotField eraseEnc g jSlot))
                  (Nat.beq (slotPart2 (slotField eraseEnc g jSlot)) (sigNib enc t)))
                (Bool.and' (Nat.blt (slotTarget (slotField eraseEnc g jSlot)) S)
                  (Nat.beq (sigField sigEnc (slotTarget (slotField eraseEnc g jSlot)))
                    (eraseAt enc t)))))
            (Bool.or' (Nat.beq t 0) (Bool.not' (Nat.beq (sigNib enc t) prev))))
          (Bool.and' (Nat.blt 0 (sigNib enc t)) (Nat.ble prev (sigNib enc t))))
        (Nat.blt t m) := rfl

private theorem outerFold_succ (S n maxNib aBound sigEnc eraseEnc labelEnc fuel s uT : ℕ) :
    outerFold S n maxNib aBound sigEnc eraseEnc labelEnc (fuel + 1) s uT =
      Bool.rec (motive := fun _ => Bool) false
        (walkFold S sigEnc eraseEnc s (sigField sigEnc s) (sigCount (sigField sigEnc s))
          (fun jSlot usum =>
            trailFold eraseEnc s
              (Bool.rec (motive := fun _ => Bool) false
                (outerFold S n maxNib aBound sigEnc eraseEnc labelEnc fuel (s + 1)
                  (uT + Nat.shiftLeft (Nat.shiftLeft usum 1) (Nat.shiftLeft s 4)))
                (Bool.and' (Nat.ble jSlot 4)
                  (Nat.beq (slotField eraseEnc s 4) (Nat.succ (Nat.shiftLeft s 5)))))
              (4 - jSlot) jSlot)
          maxNib 0 0 0 0)
        (Nat.ble (sigCount (sigField sigEnc s)) maxNib) := rfl

/-! ### Soundness of the individual loops -/

private theorem labelFold_sound {S aBound labelEnc uT : ℕ} :
    ∀ fuel i, labelFold S aBound labelEnc uT fuel i = true →
      ∀ j, i ≤ j → j < i + fuel →
        labelSignature (labelField labelEnc j) < S ∧
        labelDegree (labelField labelEnc j) =
          Nat.land
            (Nat.shiftRight uT (Nat.shiftLeft (labelSignature (labelField labelEnc j)) 4))
            65535 ∧
        labelA (labelField labelEnc j) + labelDegree (labelField labelEnc j) ≤ aBound := by
  intro fuel
  induction fuel with
  | zero => exact fun i _ j _ hj => absurd hj (by omega)
  | succ fuel ih =>
    intro i h
    rw [labelFold_succ] at h
    obtain ⟨hchk, h⟩ := bool_rec_false_true h
    simp only [Bool.and'_eq_and, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hchk
    exact forall_of_succ ⟨hchk.1.1, hchk.1.2, hchk.2⟩ (ih (i + 1) h)

private theorem trailFold_sound {eraseEnc g : ℕ} {c : Bool} :
    ∀ fuel j, trailFold eraseEnc g c fuel j = true →
      (∀ i, j ≤ i → i < j + fuel → slotField eraseEnc g i = 0) ∧ c = true := by
  intro fuel
  induction fuel with
  | zero => exact fun j h => ⟨fun i _ hi => absurd hi (by omega), h⟩
  | succ fuel ih =>
    intro j h
    rw [trailFold_succ] at h
    obtain ⟨hz, h⟩ := bool_rec_false_true h
    exact ⟨forall_of_succ (Nat.eq_of_beq_eq_true hz) (ih (j + 1) h).1, (ih (j + 1) h).2⟩

/-- The facts the nibble walk of row `g` establishes at position `p`: below the part count
`m` the nibble is positive and at least its predecessor, from `m` on it vanishes, and each
distinct-value start is matched by erase slot `distinctCount enc p`. -/
private def NibFacts (S sigEnc eraseEnc g enc m p : ℕ) : Prop :=
  (p < m → 0 < sigNib enc p ∧ (0 < p → sigNib enc (p - 1) ≤ sigNib enc p)) ∧
  (m ≤ p → sigNib enc p = 0) ∧
  (p < m → (p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1)) →
    SlotMatch S sigEnc eraseEnc g enc (distinctCount enc p) p)

private theorem walkFold_sound {S sigEnc eraseEnc g enc m : ℕ} {B : ℕ → ℕ → Bool} :
    ∀ fuel t prev jSlot usum,
      walkFold S sigEnc eraseEnc g enc m B fuel t prev jSlot usum = true →
      (0 < t → t ≤ m → prev = sigNib enc (t - 1)) →
      jSlot = distinctCount enc (min t m) →
      usum = ∑ q ∈ Finset.range (min t m), sigNib enc q →
      (∀ p, t ≤ p → p < t + fuel → NibFacts S sigEnc eraseEnc g enc m p) ∧
      B (distinctCount enc (min (t + fuel) m))
        (∑ q ∈ Finset.range (min (t + fuel) m), sigNib enc q) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro t prev jSlot usum h _ hj hu
    have hB : B jSlot usum = true := h
    subst hj hu
    exact ⟨fun p _ hp => absurd hp (by omega), by simpa using hB⟩
  | succ fuel ih =>
    intro t prev jSlot usum h hprev hj hu
    rw [walkFold_succ] at h
    rcases bool_rec_true h with ⟨hblt, h⟩ | ⟨hblt, h⟩
    · -- in-range position: `t < m`
      have ht : t < m := by simpa using hblt
      have hmin1 : min (t + 1) m = t + 1 := by omega
      have hjt : jSlot = distinctCount enc t := by rw [hj, Nat.min_eq_left ht.le]
      subst hjt
      obtain ⟨hcond, h⟩ := bool_rec_false_true h
      obtain ⟨hpos, hble⟩ : 0 < sigNib enc t ∧ prev ≤ sigNib enc t := by simpa using hcond
      have key : walkFold S sigEnc eraseEnc g enc m B fuel (t + 1) (sigNib enc t)
            (distinctCount enc (t + 1)) (usum + sigNib enc t) = true ∧
          ((t = 0 ∨ sigNib enc t ≠ sigNib enc (t - 1)) →
            SlotMatch S sigEnc eraseEnc g enc (distinctCount enc t) t) := by
        rcases bool_rec_true h with ⟨hor, h⟩ | ⟨hor, h⟩
        · -- a new distinct value starts at `t`
          obtain ⟨hslot, h⟩ := bool_rec_false_true h
          simp only [Bool.and'_eq_and, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hslot
          have hnew : t = 0 ∨ sigNib enc t ≠ sigNib enc (t - 1) := by
            rcases Nat.eq_zero_or_pos t with ht0 | htpos
            · exact Or.inl ht0
            rw [← hprev htpos ht.le]
            exact Or.inr fun hcon => by simp [hcon, Nat.ne_of_gt htpos] at hor
          simp only [distinctCount, if_pos hnew]
          exact ⟨h, fun _ => ⟨hslot.1.1, hslot.1.2, hslot.2.1, hslot.2.2⟩⟩
        · -- the value at `t` repeats the previous nibble
          have ht0 : t ≠ 0 := fun h0 => by simp [h0] at hor
          have heq : sigNib enc t = sigNib enc (t - 1) := by
            rw [← hprev (Nat.pos_of_ne_zero ht0) ht.le]
            by_contra hne
            simp [hne] at hor
          have hnotnew : ¬(t = 0 ∨ sigNib enc t ≠ sigNib enc (t - 1)) := by simp [ht0, heq]
          simp only [distinctCount, if_neg hnotnew, Nat.add_zero]
          exact ⟨h, fun hn => absurd hn hnotnew⟩
      obtain ⟨ih1, ih2⟩ := ih (t + 1) (sigNib enc t) _ (usum + sigNib enc t) key.1
        (fun _ _ => by simp) (by rw [hmin1])
        (by rw [hmin1, Finset.sum_range_succ, hu, Nat.min_eq_left ht.le])
      exact ⟨forall_of_succ ⟨fun _ => ⟨hpos, fun ht0 => by rwa [← hprev ht0 ht.le]⟩,
        fun hpm => absurd hpm (by omega), fun _ hpnew => key.2 hpnew⟩ ih1,
        by rwa [Nat.add_right_comm] at ih2⟩
    · -- out-of-range position: `m ≤ t`
      have hge : m ≤ t := Nat.le_of_not_lt (by simp [← Nat.blt_eq, hblt])
      obtain ⟨hz, h⟩ := bool_rec_false_true h
      have hminEq : min (t + 1) m = min t m := by omega
      obtain ⟨ih1, ih2⟩ := ih (t + 1) prev jSlot usum h (fun _ h2 => absurd h2 (by omega))
        (by rw [hminEq]; exact hj) (by rw [hminEq]; exact hu)
      exact ⟨forall_of_succ ⟨fun hpm => absurd hpm (by omega),
        fun _ => Nat.eq_of_beq_eq_true hz, fun hpm _ => absurd hpm (by omega)⟩ ih1,
        by rwa [Nat.add_right_comm] at ih2⟩

/-! ### The signature loop and the accumulated `u` table -/

private theorem shiftLeft_arith (u s : ℕ) :
    Nat.shiftLeft (Nat.shiftLeft u 1) (Nat.shiftLeft s 4) = 2 * u * 2 ^ (16 * s) := by
  simp [Nat.shiftLeft_eq, Nat.mul_comm, pow_mul, Nat.mul_assoc]

private theorem outerFold_sound {S n maxNib aBound sigEnc eraseEnc labelEnc : ℕ} :
    ∀ fuel s uT,
      outerFold S n maxNib aBound sigEnc eraseEnc labelEnc fuel s uT = true →
      (∀ g, s ≤ g → g < s + fuel →
        RowFacts S maxNib sigEnc eraseEnc g (sigField sigEnc g)
          (sigCount (sigField sigEnc g))) ∧
      labelFold S aBound labelEnc
        (uT + ∑ j ∈ Finset.range fuel,
          (2 * ∑ q ∈ Finset.range (sigCount (sigField sigEnc (s + j))),
            sigNib (sigField sigEnc (s + j)) q) * 2 ^ (16 * (s + j))) n 0 = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro s uT h
    have h0 : labelFold S aBound labelEnc uT n 0 = true := h
    exact ⟨fun g _ hg => absurd hg (by omega), by simpa using h0⟩
  | succ fuel ih =>
    intro s uT h
    rw [outerFold_succ] at h
    obtain ⟨hble, h⟩ := bool_rec_false_true h
    have hcount : sigCount (sigField sigEnc s) ≤ maxNib := by simpa using hble
    obtain ⟨hnib, hbase⟩ := walkFold_sound maxNib 0 0 0 0 h
      (by omega) (by simp [distinctCount]) (by simp)
    simp only [Nat.zero_add, min_eq_right hcount] at hnib hbase
    obtain ⟨hzeros, hcont⟩ := trailFold_sound _ _ hbase
    obtain ⟨hgate, hrec⟩ := bool_rec_false_true hcont
    simp only [Bool.and'_eq_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hgate
    obtain ⟨ihrows, ihlab⟩ := ih (s + 1) _ hrec
    have hrow : RowFacts S maxNib sigEnc eraseEnc s (sigField sigEnc s)
        (sigCount (sigField sigEnc s)) :=
      { count_le := hcount
        nib_pos := fun p hp => ((hnib p (Nat.zero_le p) (by omega)).1 hp).1
        nib_mono := fun p hp => ((hnib p (Nat.zero_le p) (by omega)).1 hp).2
        nib_zero := fun p hp1 hp2 => (hnib p (Nat.zero_le p) hp2).2.1 hp1
        slot_id := hgate.2
        distinct_le := hgate.1
        slot_zero := fun j hj1 hj2 => hzeros j hj1 (by omega)
        slot_match := fun p hp => (hnib p (Nat.zero_le p) (by omega)).2.2 hp }
    refine ⟨forall_of_succ hrow ihrows, ?_⟩
    convert ihlab using 2
    rw [Finset.sum_range_succ', shiftLeft_arith]
    simp only [Nat.add_zero, Nat.add_succ, Nat.succ_add]
    omega

/-! ### Extraction from the packed 16-bit table -/

/-- Packing fields below `2 ^ 16` into 16-bit lanes stays below `2 ^ (16 * K)`, and masking
lane `σ` out of the packed value recovers the field `c σ`. -/
private theorem sum_fields (c : ℕ → ℕ) :
    ∀ K, (∀ g, g < K → c g < 2 ^ 16) →
      (∑ g ∈ Finset.range K, c g * 2 ^ (16 * g)) < 2 ^ (16 * K) ∧
      ∀ σ, σ < K →
        Nat.land (Nat.shiftRight (∑ g ∈ Finset.range K, c g * 2 ^ (16 * g)) (16 * σ)) 65535 =
          c σ := by
  intro K
  induction K with
  | zero => exact fun _ => ⟨by simp, fun σ hσ => absurd hσ (Nat.not_lt_zero σ)⟩
  | succ K ihK =>
    intro hc
    obtain ⟨hbound, hex⟩ := ihK fun g hg => hc g (by omega)
    refine ⟨?_, fun σ hσ => ?_⟩
    · calc ∑ g ∈ Finset.range (K + 1), c g * 2 ^ (16 * g)
          < (c K + 1) * 2 ^ (16 * K) := by
            rw [Finset.sum_range_succ, Nat.add_mul, Nat.one_mul]
            omega
        _ ≤ 2 ^ 16 * 2 ^ (16 * K) := Nat.mul_le_mul_right _ (hc K (by omega))
        _ = 2 ^ (16 * (K + 1)) := by rw [← pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    · rw [land_mask16, shiftRight_pow_DataCheckSound, Finset.sum_range_succ]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hσ) with hlt | rfl
      · have hprev := hex σ hlt
        rw [land_mask16, shiftRight_pow_DataCheckSound] at hprev
        have hsplit : c K * 2 ^ (16 * K) =
            c K * 2 ^ (16 * (K - σ - 1)) * 2 ^ 16 * 2 ^ (16 * σ) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, ← pow_add, ← pow_add,
            (by omega : 16 * (K - σ - 1) + (16 + 16 * σ) = 16 * K)]
        rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (16 * σ)),
          Nat.add_mul_mod_self_right]
        exact hprev
      · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos (16 * σ)), Nat.div_eq_of_lt hbound,
          Nat.zero_add, Nat.mod_eq_of_lt (hc σ (by omega))]

/-! ### The two soundness theorems -/

/-- Soundness of phase A of `cert246Kernel.dataCheck`: every signature row below `S` satisfies
`RowFacts` for its field and part count. -/
theorem dataCheck_sig_sound {S n maxNib aBound sigEnc eraseEnc labelEnc : ℕ}
    (h : dataCheck S n maxNib aBound sigEnc eraseEnc labelEnc = true) :
    ∀ g < S, RowFacts S maxNib sigEnc eraseEnc g (sigField sigEnc g)
      (sigCount (sigField sigEnc g)) := by
  rw [dataCheck_eq_outerFold] at h
  exact fun g hg => (outerFold_sound S 0 0 h).1 g (Nat.zero_le g) (by omega)

/-- Soundness of phase B of `cert246Kernel.dataCheck`: every label below `n` has an in-range
signature index, a `u` field equal to twice the nibble sum of its signature, and slack
plus `u` at most `aBound`. -/
theorem dataCheck_label_sound {S n maxNib aBound sigEnc eraseEnc labelEnc : ℕ}
    (hmax : maxNib ≤ 12) (h : dataCheck S n maxNib aBound sigEnc eraseEnc labelEnc = true) :
    ∀ i < n,
      labelSignature (labelField labelEnc i) < S ∧
      labelDegree (labelField labelEnc i) =
        2 * ∑ p ∈ Finset.range
            (sigCount (sigField sigEnc (labelSignature (labelField labelEnc i)))),
          sigNib (sigField sigEnc (labelSignature (labelField labelEnc i))) p ∧
      labelA (labelField labelEnc i) + labelDegree (labelField labelEnc i) ≤ aBound := by
  intro i hi
  have hrows := dataCheck_sig_sound h
  rw [dataCheck_eq_outerFold] at h
  obtain ⟨_, hlab⟩ := outerFold_sound S 0 0 h
  simp only [Nat.zero_add] at hlab
  obtain ⟨hσ, hU, hA⟩ := labelFold_sound n 0 hlab i (Nat.zero_le i) (by omega)
  refine ⟨hσ, ?_, hA⟩
  have hsh : Nat.shiftLeft (labelSignature (labelField labelEnc i)) 4 =
      16 * labelSignature (labelField labelEnc i) := by simp [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hU, hsh]
  refine (sum_fields _ S fun g hg => ?_).2 _ hσ
  have hsum : (∑ q ∈ Finset.range (sigCount (sigField sigEnc g)),
      sigNib (sigField sigEnc g) q) ≤ sigCount (sigField sigEnc g) * 15 := by
    simpa using Finset.sum_le_card_nsmul (Finset.range (sigCount (sigField sigEnc g)))
      (fun q => sigNib (sigField sigEnc g) q) 15 fun q _ => Nat.and_le_right
  have hm := (hrows g hg).count_le
  omega

end dataCheckSound

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.Direct.DecodeSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Soundness of signature decoding

Relates `cert246Kernel.decodeSig` to the nibble accessors `cert246Data.sigCount` and
`cert246Data.sigNib`, and describes the effect of `cert246Data.eraseAt` on the decoded multiset.
-/


namespace PrimeGaps.Gap246

section decodeSound

open cert246Kernel
open cert246Data (sigField sigCount sigNib eraseAt)


/-! ### Nibble arithmetic -/

/-- Nibble `i` of `x`. -/
private def nib (x i : ℕ) : ℕ := x / 2 ^ (4 * i) % 16

private theorem land_mask (x k : ℕ) : Nat.land x (Nat.sub (2 ^ k) 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem shiftRight_pow_DecodeSound (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

private theorem shiftLeft_pow (x k : ℕ) : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k

private theorem land_fifteen_DecodeSound (x : ℕ) : Nat.land x 15 = x % 16 := land_mask x 4

private theorem shl2 (n : ℕ) : Nat.shiftLeft n 2 = 4 * n := by
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

private theorem sigCount_eq_mod_DecodeSound (enc : ℕ) : sigCount enc = enc % 16 := land_fifteen_DecodeSound enc

private theorem sigNib_eq_nib (enc j : ℕ) : sigNib enc j = nib enc (j + 1) := by
  unfold sigNib nib
  rw [land_fifteen_DecodeSound, shl2, shiftRight_pow_DecodeSound]

private theorem nib_zero (x : ℕ) : nib x 0 = x % 16 := by simp [nib]

/-- Nibbles below the split point of `L + H * 2 ^ (4 * n)` come from `L`. -/
private theorem nib_add_of_lt {L H n i : ℕ} (hi : i < n) :
    nib (L + H * 2 ^ (4 * n)) i = nib L i := by
  have hk : H * 2 ^ (4 * n) = 2 ^ (4 * i) * (16 * (H * 2 ^ (4 * (n - i) - 4))) := by
    rw [(by omega : 4 * n = 4 * i + (4 + (4 * (n - i) - 4))), pow_add, pow_add]
    ring_nf
  unfold nib
  rw [hk, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (4 * i)), Nat.add_mul_mod_self_left]

/-- Nibbles at or above the split point of `L + H * 2 ^ (4 * n)` come from `H`. -/
private theorem nib_add_of_ge {L H n i : ℕ} (hL : L < 2 ^ (4 * n)) (hi : n ≤ i) :
    nib (L + H * 2 ^ (4 * n)) i = nib H (i - n) := by
  have hsplit : (2 : ℕ) ^ (4 * i) = 2 ^ (4 * n) * 2 ^ (4 * (i - n)) := by
    rw [← pow_add, (by omega : 4 * n + 4 * (i - n) = 4 * i)]
  unfold nib
  rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (4 * n)),
    Nat.div_eq_of_lt hL, Nat.zero_add]

/-- For a positive low nibble, nibble `i > 0` of `x - 1` agrees with nibble `i` of `x`. -/
private theorem nib_sub_one {x i : ℕ} (hx : 0 < x % 16) (hi : 0 < i) :
    nib (x - 1) i = nib x i := by
  have h16 : (2 : ℕ) ^ (4 * i) = 16 * 2 ^ (4 * (i - 1)) := by
    rw [(by norm_num : (16 : ℕ) = 2 ^ 4), ← pow_add, (by omega : 4 + 4 * (i - 1) = 4 * i)]
  unfold nib
  rw [h16, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    (by omega : (x - 1) / 16 = x / 16)]

private theorem nib_div (x k j : ℕ) : nib (x / 2 ^ (4 * k)) j = nib x (k + j) := by
  unfold nib
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add]

/-! ### The effect of `cert246Data.eraseAt` on the nibbles -/

private theorem eraseAt_eq (enc t : ℕ) :
    eraseAt enc t =
      enc % 2 ^ (4 * (t + 1)) - 1 + enc / 2 ^ (4 * (t + 2)) * 2 ^ (4 * (t + 1)) := by
  unfold eraseAt
  rw [shl2, shl2, shiftLeft_pow, Nat.one_mul, land_mask, shiftRight_pow_DecodeSound, shiftLeft_pow]
  rfl

/-- Erasing nibble `t` decrements the count nibble, reproduces the nibbles below `t + 1`,
and pulls every higher nibble down one place. -/
private theorem nib_eraseAt {enc t : ℕ} (ht : t < sigCount enc) (i : ℕ) :
    nib (eraseAt enc t) i =
      if i = 0 then sigCount enc - 1 else if i < t + 1 then nib enc i else nib enc (i + 1) := by
  have hAmod : enc % 2 ^ (4 * (t + 1)) % 16 = enc % 16 := Nat.mod_mod_of_dvd enc
    (by rw [(by norm_num : (16 : ℕ) = 2 ^ 4)]; exact Nat.pow_dvd_pow 2 (by omega))
  have hcount : sigCount enc = enc % 16 := sigCount_eq_mod_DecodeSound enc
  have hmod : enc % 2 ^ (4 * (t + 1)) < 2 ^ (4 * (t + 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hApos : 0 < enc % 2 ^ (4 * (t + 1)) % 16 := by omega
  have hencsplit : enc =
      enc % 2 ^ (4 * (t + 1)) + enc / 2 ^ (4 * (t + 1)) * 2 ^ (4 * (t + 1)) :=
    (Nat.mod_add_div' enc _).symm
  rw [eraseAt_eq]
  split_ifs with h1 h2
  · rw [h1, nib_add_of_lt (by omega), nib_zero]
    omega
  · rw [nib_add_of_lt h2, nib_sub_one hApos (by omega)]
    conv_rhs => rw [hencsplit]
    rw [nib_add_of_lt h2]
  · rw [nib_add_of_ge (by omega) (by omega), nib_div]
    congr 1
    omega

private theorem sigCount_eraseAt {enc t : ℕ} (ht : t < sigCount enc) :
    sigCount (eraseAt enc t) = sigCount enc - 1 := by
  rw [sigCount_eq_mod_DecodeSound (eraseAt enc t), ← nib_zero, nib_eraseAt ht, if_pos rfl]

private theorem sigNib_eraseAt {enc t : ℕ} (ht : t < sigCount enc) (q : ℕ) :
    sigNib (eraseAt enc t) q = if q < t then sigNib enc q else sigNib enc (q + 1) := by
  grind [sigNib_eq_nib, nib_eraseAt]

/-! ### The decoded multiset as a mapped list -/

/-- `cert246Kernel.decodeSig` maps twice the nibble over the part positions. -/
theorem decodeSig_eq_map (enc : ℕ) :
    decodeSig enc = ↑((List.range (sigCount enc)).map fun p => 2 * sigNib enc p) := by
  rw [sigCount_eq_mod_DecodeSound]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  rw [sigNib_eq_nib, nib, Nat.shiftRight_eq_div_pow]

/-- A signature with only positive nibbles decodes to a multiset of positive parts. -/
theorem zero_notMem_decodeSig {enc : ℕ} (h : ∀ p < sigCount enc, 0 < sigNib enc p) :
    (0 : ℕ) ∉ decodeSig enc := by
  simp only [decodeSig_eq_map, Multiset.mem_coe, List.mem_map, List.mem_range, not_exists]
  grind

/-! ### Erasing one position from a mapped range -/

/-- Erasing the value at position `t` from a range map is the range map that skips `t`. -/
private theorem coe_map_range_erase (f : ℕ → ℕ) :
    ∀ n t, t ≤ n →
      (↑((List.range (n + 1)).map f) : Multiset ℕ).erase (f t) =
        ↑((List.range n).map fun q => if q < t then f q else f (q + 1)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    obtain rfl : t = 0 := by omega
    simp
  | succ n ih =>
    intro t ht
    rw [List.range_succ, List.map_append, ← Multiset.coe_add]
    rcases Nat.lt_or_ge t (n + 1) with hlt | hge
    · rw [Multiset.erase_add_left_pos _
        (Multiset.mem_coe.mpr (List.mem_map_of_mem (List.mem_range.mpr hlt))),
        ih t (by omega), List.range_succ, List.map_append, ← Multiset.coe_add]
      simp [Nat.not_lt.2 (by omega : t ≤ n)]
    · obtain rfl : t = n + 1 := by omega
      rw [(by rw [add_comm]; rfl : (↑((List.range (n + 1)).map f) : Multiset ℕ) +
          ↑(List.map f [n + 1]) = f (n + 1) ::ₘ ↑((List.range (n + 1)).map f)),
        Multiset.erase_cons_head]
      exact congrArg _ (List.map_congr_left fun q hq => (if_pos (List.mem_range.mp hq)).symm)

/-- Erasing nibble `t` erases one copy of that part from the decoded multiset. -/
theorem decodeSig_eraseAt {enc t : ℕ} (ht : t < sigCount enc) :
    decodeSig (eraseAt enc t) = (decodeSig enc).erase (2 * sigNib enc t) := by
  obtain ⟨n, hn⟩ : ∃ n, sigCount enc = n + 1 := ⟨sigCount enc - 1, by omega⟩
  rw [decodeSig_eq_map, decodeSig_eq_map, sigCount_eraseAt ht, hn, Nat.add_sub_cancel,
    coe_map_range_erase (fun p => 2 * sigNib enc p) n t (by omega)]
  refine congrArg _ (List.map_congr_left fun q _ => ?_)
  rw [sigNib_eraseAt ht]
  split <;> rfl

/-! ### Distinct-value starts enumerate the support -/

/-- Every part position shares its nibble with a distinct-value start. -/
private theorem exists_start {enc : ℕ} :
    ∀ p < sigCount enc, ∃ q < sigCount enc,
      (q = 0 ∨ sigNib enc q ≠ sigNib enc (q - 1)) ∧ sigNib enc q = sigNib enc p := by
  intro p
  induction p with
  | zero => exact fun hp => ⟨0, hp, Or.inl rfl, rfl⟩
  | succ p ih =>
    intro hp
    by_cases hstart : p + 1 = 0 ∨ sigNib enc (p + 1) ≠ sigNib enc (p + 1 - 1)
    · exact ⟨p + 1, hp, hstart, rfl⟩
    · obtain ⟨q, hq, hqs, hqv⟩ := ih (by omega)
      grind

/-- The images of the distinct-value starts are exactly the distinct decoded parts. -/
theorem distinct_starts_enumerate (enc : ℕ) :
    {p ∈ Finset.range (sigCount enc) |
        p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1)}.image
      (fun p => 2 * sigNib enc p) = (decodeSig enc).toFinset := by
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Multiset.mem_toFinset,
    decodeSig_eq_map, Multiset.mem_coe, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqs, hqv⟩ := exists_start p hp
    exact ⟨q, ⟨hq, hqs⟩, by rw [hqv]⟩

end decodeSound

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.Spec -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Mathematical specification of the nilpotent moment ladder -/


open scoped Nat

namespace PrimeGaps.Gap246

open Finset

/-- A factorial-moment table indexed by two signatures. -/
abbrev MomentState := Multiset ℕ → Multiset ℕ → ℕ

/-- The identity-free part of the coordinate-splitting transition. -/
def nilStep (state : MomentState) (α β : Multiset ℕ) : ℕ :=
  (∑ y ∈ β.toFinset, y ! * state α (β.erase y)) +
    ∑ x ∈ α.toFinset, (x ! * state (α.erase x) β +
      ∑ y ∈ β.toFinset, (x + y)! * state (α.erase x) (β.erase y))

/-- The identity-free transition as an additive endomorphism. -/
def nilOperator : AddMonoid.End MomentState where
  toFun := nilStep
  map_zero' := by
    funext α β
    simp [nilStep]
  map_add' left right := by
    funext α β
    simp only [Pi.add_apply, nilStep, mul_add, Finset.sum_add_distrib]
    ac_rfl

/-- Level-zero table. -/
def nilBase : MomentState := fun α β ↦ if α = 0 ∧ β = 0 then 1 else 0

/-- The `r`th power of the identity-free transition applied to level zero. -/
def nilMoment (r : ℕ) : MomentState := (nilOperator ^ r) nilBase

/-- The ordinary moment reconstructed by the binomial theorem. -/
def binomialMoment (dimension : ℕ) : MomentState := fun α β ↦
  ∑ r ∈ Finset.range (dimension + 1), dimension.choose r * nilMoment r α β

/-- The full recurrence is the identity plus its identity-free part. -/
theorem fullStep_eq_add_nilStep (state : MomentState) {α β : Multiset ℕ}
    (hα : 0 ∉ α) (hβ : 0 ∉ β) :
    (∑ x ∈ insert 0 α.toFinset, ∑ y ∈ insert 0 β.toFinset,
      (x + y)! * state (α.erase x) (β.erase y)) =
        state α β + nilStep state α β := by
  have hαfin : 0 ∉ α.toFinset := by simpa
  have hβfin : 0 ∉ β.toFinset := by simpa
  simp only [Finset.sum_insert hαfin, Finset.sum_insert hβfin, nilStep,
    Multiset.erase_of_notMem hα, Multiset.erase_of_notMem hβ, Nat.zero_add,
    Nat.add_zero, Nat.factorial_zero, one_mul]
  ac_rfl

/-- The mathematical factorial moment is the binomial reconstruction of nilpotent powers. -/
theorem facMomentNat_eq_binomialMoment {α β : Multiset ℕ} (hα : 0 ∉ α) (hβ : 0 ∉ β) :
    ∀ dimension, facMomentNat dimension α β = binomialMoment dimension α β := by
  intro dimension
  have hiterate : ∀ n (left right : Multiset ℕ), 0 ∉ left → 0 ∉ right →
      facMomentNat n left right = ((nilOperator + 1) ^ n) nilBase left right := by
    intro n
    induction n with
    | zero =>
        intro left right hleft hright
        simpa [nilBase] using facMomentNat_zero left right hleft hright
    | succ n inductionHypothesis =>
        intro left right hleft hright
        rw [facMomentNat_succ hleft hright]
        calc
          (∑ x ∈ insert 0 left.toFinset, ∑ y ∈ insert 0 right.toFinset,
              (x + y)! * facMomentNat n (left.erase x) (right.erase y)) =
              ∑ x ∈ insert 0 left.toFinset, ∑ y ∈ insert 0 right.toFinset,
                (x + y)! * ((nilOperator + 1) ^ n) nilBase
                  (left.erase x) (right.erase y) := by
            refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
            rw [inductionHypothesis (left.erase x) (right.erase y)
              (fun h ↦ hleft (Multiset.mem_of_mem_erase h))
              (fun h ↦ hright (Multiset.mem_of_mem_erase h))]
          _ = ((nilOperator + 1) ^ n) nilBase left right +
              nilStep (((nilOperator + 1) ^ n) nilBase) left right :=
            fullStep_eq_add_nilStep _ hleft hright
          _ = (nilOperator + 1) (((nilOperator + 1) ^ n) nilBase) left right :=
            Nat.add_comm _ _
          _ = ((nilOperator + 1) ^ (n + 1)) nilBase left right := by
            rw [pow_succ']
            rfl
  rw [hiterate dimension α β hα hβ]
  have hbinomial := congrArg (fun operator : AddMonoid.End MomentState ↦
    operator nilBase α β) ((Commute.one_right nilOperator).add_pow dimension)
  have sum_apply (indices : Finset ℕ) (operator : ℕ → AddMonoid.End MomentState) :
      (∑ r ∈ indices, operator r) nilBase α β = ∑ r ∈ indices, operator r nilBase α β := by
    induction indices using Finset.induction_on with
    | empty => rfl
    | @insert r indices hr inductionHypothesis =>
        rw [sum_insert hr, sum_insert hr]
        calc
          (operator r + ∑ i ∈ indices, operator i) nilBase α β =
              operator r nilBase α β + (∑ i ∈ indices, operator i) nilBase α β :=
            congrArg (fun state : MomentState ↦ state α β)
              (AddMonoidHom.add_apply (operator r) (∑ i ∈ indices, operator i) nilBase)
          _ = operator r nilBase α β + ∑ i ∈ indices, operator i nilBase α β := by
            rw [inductionHypothesis]
  calc
    ((nilOperator + 1) ^ dimension) nilBase α β =
        (∑ r ∈ range (dimension + 1),
          nilOperator ^ r * ↑(dimension.choose r)) nilBase α β := by
      simpa only [one_pow, mul_one] using hbinomial
    _ = binomialMoment dimension α β := by
      rw [binomialMoment, sum_apply]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [congrFun
          (AddMonoid.End.coe_mul MomentState (nilOperator ^ r) (↑(dimension.choose r))) nilBase,
        Function.comp_apply, AddMonoid.End.natCast_apply, map_nsmul]
      rfl

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.CheckSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-! # Soundness of the shared packed moment inputs -/


open scoped Nat

namespace PrimeGaps.Gap246

open cert246Kernel

/-! ## Factorial-table soundness -/

private theorem shiftRight_shiftRight_CheckSound (x a b : ℕ) :
    (x.shiftRight a).shiftRight b = x.shiftRight (a + b) :=
  (Nat.shiftRight_add x a b).symm

/-- A successful factorial-table check identifies every inspected field. -/
theorem factCheck_sound {mask count factT : ℕ}
    (h : cert246Kernel.factCheck mask count factT = true) :
    ∀ k < count, (factT.shiftRight (256 * k)).land mask = k ! := by
  suffices aux : ∀ fuel i current, current = factT.shiftRight (256 * i) →
      Nat.rec
        (fun _ _ value ↦ value.beq 0)
        (fun _ ih index factorial value ↦
          Bool.rec false
            (ih index.succ (factorial * index.succ) (value.shiftRight 256))
            ((value.land mask).beq factorial))
        fuel i (i !) current = true →
      ∀ k, i ≤ k → k < i + fuel →
        (factT.shiftRight (256 * k)).land mask = (k !) by
    intro k hk
    exact aux count 0 factT (by simp) h k (Nat.zero_le k) (by omega)
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ _ upper ↦ by omega
  | succ remaining inductionHypothesis =>
      intro i current hcurrent hfold k lower upper
      dsimp only at hfold
      rcases hfield : (current.land mask).beq (i !) with _ | _ <;>
        rw [hfield] at hfold
      · simp at hfold
      · rcases Nat.eq_or_lt_of_le lower with rfl | lower'
        · rw [← hcurrent]
          exact Nat.eq_of_beq_eq_true hfield
        · have hstep : i ! * i.succ = (i + 1)! := by
            simp [Nat.factorial_succ, Nat.mul_comm]
          refine inductionHypothesis (i + 1) (current.shiftRight 256) ?_
            (by rwa [hstep] at hfold) k lower' (by omega)
          rw [hcurrent, shiftRight_shiftRight_CheckSound,
            (by omega : 256 * i + 256 = 256 * (i + 1))]

/-! ## Signature-encoding soundness -/

/-- A short-circuiting scan used to expose the inner recursion of `encCheck`. -/
private noncomputable def nibScan
    (check : ℕ → Bool) (continuation : Bool) (fuel cursor : ℕ) : Bool :=
  Nat.rec
    (fun _ ↦ continuation)
    (fun _ inductionHypothesis cursor' ↦
      Bool.rec false (inductionHypothesis cursor'.succ) (check cursor'))
    fuel cursor

private theorem nibScan_sound {check : ℕ → Bool} {continuation : Bool} :
    ∀ fuel cursor, nibScan check continuation fuel cursor = true →
      (∀ j, cursor ≤ j → j < cursor + fuel → check j = true) ∧ continuation = true := by
  intro fuel
  induction fuel with
  | zero => exact fun cursor h ↦ ⟨fun j _ upper ↦ absurd upper (by omega), h⟩
  | succ fuel inductionHypothesis =>
      intro cursor h
      dsimp [nibScan] at h
      rcases hcheck : check cursor with _ | _
      · simp [hcheck] at h
      · rw [hcheck] at h
        obtain ⟨hall, hcontinuation⟩ := inductionHypothesis (cursor + 1) h
        refine ⟨fun j lower upper ↦ ?_, hcontinuation⟩
        rcases Nat.eq_or_lt_of_le lower with rfl | lower'
        · exact hcheck
        · exact hall j (by omega) (by omega)

/-- The row recursion definitionally equal to `cert246Kernel.encCheck`. -/
private noncomputable def encRows (maxNib partBound sigEnc : ℕ) : ℕ → ℕ → Bool
    := fun fuel row ↦
  Nat.rec
    (fun _ ↦ true)
    (fun _ inductionHypothesis row' ↦
      let enc := cert246Data.sigField sigEnc row'
      Bool.rec false
        (nibScan (fun t ↦ (cert246Data.sigNib enc t).ble partBound)
          (inductionHypothesis row'.succ) maxNib 0)
        (enc.blt (Nat.shiftLeft 1 (Nat.shiftLeft (maxNib + 1) 2))))
    fuel row

private theorem encCheck_eq_rows (S maxNib partBound sigEnc : ℕ) :
    cert246Kernel.encCheck S maxNib partBound sigEnc =
      encRows maxNib partBound sigEnc S 0 := rfl

private theorem encodingBound (maxNib : ℕ) :
    1 <<< ((maxNib + 1) <<< 2) = 2 ^ (4 * (maxNib + 1)) := by
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

private theorem encRows_sound (maxNib partBound sigEnc : ℕ) :
    ∀ fuel row, encRows maxNib partBound sigEnc fuel row = true →
      ∀ g, row ≤ g → g < row + fuel →
        cert246Data.sigField sigEnc g < 2 ^ (4 * (maxNib + 1)) ∧
          ∀ t < maxNib,
            cert246Data.sigNib (cert246Data.sigField sigEnc g) t ≤ partBound := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ upper ↦ absurd upper (by omega)
  | succ fuel inductionHypothesis =>
      intro row h
      dsimp [encRows] at h
      rcases hbound : (cert246Data.sigField sigEnc row).blt
          (1 <<< ((maxNib + 1) <<< 2)) with _ | _ <;>
        rw [hbound] at h
      · simp at h
      · obtain ⟨hparts, hrest⟩ := nibScan_sound maxNib 0 h
        rw [encodingBound] at hbound
        have hinduction := inductionHypothesis (row + 1) hrest
        grind [Nat.le_of_ble_eq_true, Nat.blt_eq]

/-- A successful encoding check bounds every encoding and each inspected halved part. -/
theorem encCheck_sound {S maxNib partBound sigEnc : ℕ}
    (h : cert246Kernel.encCheck S maxNib partBound sigEnc = true) :
    ∀ g < S, cert246Data.sigField sigEnc g < 2 ^ (4 * (maxNib + 1)) ∧
      ∀ t < maxNib, cert246Data.sigNib (cert246Data.sigField sigEnc g) t ≤ partBound := by
  rw [encCheck_eq_rows] at h
  exact fun g hg ↦ encRows_sound maxNib partBound sigEnc S 0 h g (Nat.zero_le g) (by omega)

private theorem boolRecContinuation_sound (check : ℕ → Bool) (continuation : Bool) :
    ∀ count cursor,
      Nat.rec (motive := fun _ ↦ ℕ → Bool)
          (fun _ ↦ continuation)
          (fun _ inductionHypothesis index ↦
            Bool.rec false (inductionHypothesis index.succ) (check index))
          count cursor = true →
        (∀ index, cursor ≤ index → index < cursor + count → check index = true) ∧
          continuation = true := by
  intro count
  induction count with
  | zero =>
      intro cursor h
      exact ⟨fun index _ hupper ↦ absurd hupper (by omega), h⟩
  | succ count inductionHypothesis =>
      intro cursor hscan
      dsimp only at hscan
      rcases hcheck : check cursor with _ | _
      · simp [hcheck] at hscan
      · rw [hcheck] at hscan
        obtain ⟨hrest, hcontinuation⟩ := inductionHypothesis cursor.succ hscan
        refine ⟨fun index hlower hupper ↦ ?_, hcontinuation⟩
        rcases Nat.eq_or_lt_of_le hlower with rfl | hlower
        · exact hcheck
        · exact hrest index (by omega) (by omega)

/-- A successful packed erase-target check validates every represented erasure and identity. -/
theorem eraseTargetCheck_sound
    {signatureCount degreeBound eraseCs erasePmask sigEnc : ℕ}
    {eraseTargetTree : Lean.RArray ℕ}
    (hcheck : cert246Data.eraseTargetCheck signatureCount degreeBound eraseCs erasePmask
      sigEnc eraseTargetTree = true) :
    ∀ row < signatureCount,
      cert246Data.treeAt eraseCs erasePmask 16 65535 eraseTargetTree
          (row * (degreeBound + 1)) = row ∧
        ∀ position < cert246Data.sigCount (cert246Data.sigField sigEnc row),
          let enc := cert246Data.sigField sigEnc row
          let target := cert246Data.treeAt eraseCs erasePmask 16 65535 eraseTargetTree
            (row * (degreeBound + 1) + 2 * cert246Data.sigNib enc position)
          target < signatureCount ∧
            cert246Data.sigField sigEnc target = cert246Data.eraseAt enc position := by
  intro row hrow
  unfold cert246Data.eraseTargetCheck at hcheck
  have hrowCheck := (boolRecContinuation_sound
    (fun row ↦
      let enc := cert246Data.sigField sigEnc row
      Nat.rec (motive := fun _ ↦ ℕ → Bool)
        (fun _ ↦ Nat.beq
          (cert246Data.treeAt eraseCs erasePmask 16 65535 eraseTargetTree
            (row * (degreeBound + 1))) row)
        (fun _ positionHypothesis position ↦
          let target := cert246Data.treeAt eraseCs erasePmask 16 65535 eraseTargetTree
            (row * (degreeBound + 1) + 2 * cert246Data.sigNib enc position)
          Bool.rec false (positionHypothesis position.succ)
            (Bool.and' (Nat.blt target signatureCount)
              (Nat.beq (cert246Data.sigField sigEnc target)
                (cert246Data.eraseAt enc position))))
        (cert246Data.sigCount enc) 0)
    true signatureCount 0 hcheck).1 row (by omega) (by omega)
  dsimp only at hrowCheck
  let enc := cert246Data.sigField sigEnc row
  let check := fun position ↦
    let target := cert246Data.treeAt eraseCs erasePmask 16 65535 eraseTargetTree
      (row * (degreeBound + 1) + 2 * cert246Data.sigNib enc position)
    Bool.and' (Nat.blt target signatureCount)
      (Nat.beq (cert246Data.sigField sigEnc target) (cert246Data.eraseAt enc position))
  have hentries := boolRecContinuation_sound check
    (Nat.beq
      (cert246Data.treeAt eraseCs erasePmask 16 65535 eraseTargetTree
        (row * (degreeBound + 1))) row)
    (cert246Data.sigCount enc) 0 (by
      simpa only [enc, check] using hrowCheck)
  refine ⟨Nat.beq_eq.mp hentries.2, fun position hposition ↦ ?_⟩
  have hposition' : position < cert246Data.sigCount enc := by
    simpa only [enc] using hposition
  simpa only [check, enc, Bool.and'_eq_and, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using
    hentries.1 position (by omega) (by omega)

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Data.Sound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Soundness of the dependency-isolated packed certificate data -/


open scoped Nat

namespace PrimeGaps.Gap246

open Finset

/-- Every generated signature row is structurally well formed. -/
theorem certRows : ∀ row < 272, RowFacts 272 12 cert246Data.sigEnc
    cert246Data.eraseEnc row (cert246Data.sigField cert246Data.sigEnc row)
      (cert246Data.sigCount (cert246Data.sigField cert246Data.sigEnc row)) :=
  dataCheck_sig_sound cert246Data.shared_checks.1

/-- Every generated signature encoding fits its inspected nibbles. -/
theorem certEncoding : ∀ row < 272,
    cert246Data.sigField cert246Data.sigEnc row < 2 ^ (4 * (12 + 1)) :=
  fun row hrow ↦ (encCheck_sound cert246Data.shared_checks.2.1 row hrow).1

/-- Every halved signature part is at most twelve. -/
theorem certParts : ∀ row < 272, ∀ position < 12,
    cert246Data.sigNib (cert246Data.sigField cert246Data.sigEnc row) position ≤ 12 :=
  fun row hrow ↦ (encCheck_sound cert246Data.shared_checks.2.1 row hrow).2

/-- Every needed factorial-table field is its mathematical factorial. -/
theorem certFactorials : ∀ n ≤ 48,
    cert246Data.factAt cert246Data.factT n = n ! := fun n hn ↦ by
  simpa [cert246Data.factAt, Nat.shiftLeft_eq, Nat.mul_comm] using
    factCheck_sound cert246Data.shared_checks.2.2.2 n (by omega)

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.NilSupport -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-! # Support bounds for the nilpotent moment ladder -/


namespace PrimeGaps.Gap246

open Finset

/-- Successive nilpotent levels are obtained by applying the identity-free transition. -/
theorem nilMoment_succ (level : ℕ) : nilMoment (level + 1) = nilStep (nilMoment level) := by
  funext α β
  unfold nilMoment
  rw [pow_succ',
    congrFun (AddMonoid.End.coe_mul MomentState nilOperator (nilOperator ^ level)) nilBase,
    Function.comp_apply]
  rfl

/-- A genuine erasure reduces the cardinality by one. -/
private theorem card_erase_one {signature : Multiset ℕ} {part : ℕ}
    (hpart : part ∈ signature) : (signature.erase part).card + 1 = signature.card := by
  rw [Multiset.card_erase_of_mem hpart]
  simpa [Nat.succ_eq_add_one] using
    Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨part, hpart⟩)

/-- Level `level + 1` vanishes as soon as level `level` vanishes on every pair reachable by
erasing one part from either side. -/
private theorem nilMoment_succ_eq_zero {level : ℕ} {α β : Multiset ℕ}
    (hα : ∀ x ∈ α.toFinset, nilMoment level (α.erase x) β = 0)
    (hβ : ∀ y ∈ β.toFinset, nilMoment level α (β.erase y) = 0)
    (hαβ : ∀ x ∈ α.toFinset, ∀ y ∈ β.toFinset,
      nilMoment level (α.erase x) (β.erase y) = 0) :
    nilMoment (level + 1) α β = 0 := by
  rw [nilMoment_succ, nilStep]
  refine Nat.add_eq_zero_iff.mpr
    ⟨Finset.sum_eq_zero fun y hy ↦ ?_, Finset.sum_eq_zero fun x hx ↦ ?_⟩
  · rw [hβ y hy, Nat.mul_zero]
  · rw [hα x hx, Nat.mul_zero, Nat.zero_add]
    exact Finset.sum_eq_zero fun y hy ↦ by rw [hαβ x hx y hy, Nat.mul_zero]

/-- The cardinality of an erasure of a member of `α.toFinset`. -/
private theorem card_erase_toFinset {α : Multiset ℕ} {x : ℕ} (hx : x ∈ α.toFinset) :
    (α.erase x).card + 1 = α.card :=
  card_erase_one (Multiset.mem_toFinset.mp hx)

/-- Level `r` vanishes on pairs containing fewer than `r` parts in total. -/
theorem nilMoment_eq_zero_of_count_lt : ∀ level (α β : Multiset ℕ),
    α.card + β.card < level → nilMoment level α β = 0 := by
  intro level
  induction level with
  | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ level inductionHypothesis =>
      intro α β hcount
      exact nilMoment_succ_eq_zero
        (fun x hx ↦ inductionHypothesis _ _ (by have := card_erase_toFinset hx; omega))
        (fun y hy ↦ inductionHypothesis _ _ (by have := card_erase_toFinset hy; omega))
        (fun x hx y hy ↦ inductionHypothesis _ _ (by
          have hxc := card_erase_toFinset hx
          have hyc := card_erase_toFinset hy
          omega))

/-- Level `r` vanishes on pairs containing more than `2r` parts in total. -/
theorem nilMoment_eq_zero_of_count_gt : ∀ level (α β : Multiset ℕ),
    2 * level < α.card + β.card → nilMoment level α β = 0 := by
  intro level
  induction level with
  | zero =>
      intro α β hcount
      simp only [nilMoment, pow_zero, AddMonoid.End.one_apply, nilBase]
      by_cases hzero : α = 0 ∧ β = 0
      · obtain ⟨rfl, rfl⟩ := hzero
        simp at hcount
      · simp [hzero]
  | succ level inductionHypothesis =>
      intro α β hcount
      exact nilMoment_succ_eq_zero
        (fun x hx ↦ inductionHypothesis _ _ (by have := card_erase_toFinset hx; omega))
        (fun y hy ↦ inductionHypothesis _ _ (by have := card_erase_toFinset hy; omega))
        (fun x hx y hy ↦ inductionHypothesis _ _ (by
          have hxc := card_erase_toFinset hx
          have hyc := card_erase_toFinset hy
          omega))

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.ScanLemmas -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-! # Decoding lemmas for the checked signature rows

The scan of a checked signature row is shared by the two consumers of the packed moment
data: the hoisted ladder (`PrimeGapsCert.Gap246.Moments.Direct.LadderSound`) and the
identity-free table entry (`PrimeGapsCert.Gap246.Moments.NilEntrySound`). `row_sum_eq`
is the interface both use: the gated sum over the five erase slots of a row is the sum
over the distinct parts of its decoded signature together with `0`.
-/


namespace PrimeGaps.Gap246

section scanLemmas

open cert246Kernel Nat
open cert246Data (sigField sigCount sigNib eraseAt slotField slotUsed slotPart2 slotTarget)

/-! ### Distinct-value starts and slot indices -/

/-- A distinct-value start increments the running count of distinct-value starts. -/
theorem distinctCount_succ_of_start {enc p : ℕ}
    (h : p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1)) :
    distinctCount enc (p + 1) = distinctCount enc p + 1 := by simp [distinctCount, h]

/-- The running count of distinct-value starts is monotone in the cursor. -/
theorem distinctCount_mono (enc : ℕ) {a b : ℕ} (hab : a ≤ b) :
    distinctCount enc a ≤ distinctCount enc b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (by simp only [distinctCount]; split <;> omega)

/-- Every slot index below the row's distinct-part count comes from a distinct-value start. -/
theorem exists_start_of_lt (enc : ℕ) : ∀ m j, j < distinctCount enc m →
    ∃ p < m, (p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1)) ∧ distinctCount enc p = j := by
  intro m
  induction m with
  | zero => exact fun j hj => by simp [distinctCount] at hj
  | succ m ih =>
    intro j hj
    rcases Nat.lt_or_ge j (distinctCount enc m) with h1 | h1
    · obtain ⟨p, hp, h2, h3⟩ := ih j h1
      exact ⟨p, by omega, h2, h3⟩
    · have hs : m = 0 ∨ sigNib enc m ≠ sigNib enc (m - 1) := by grind [distinctCount]
      rw [distinctCount_succ_of_start hs] at hj
      exact ⟨m, by omega, hs, by omega⟩

/-- A distinct-value start has a slot index below the row's distinct-part count. -/
theorem distinctCount_lt {enc m p : ℕ} (hp : p < m)
    (hs : p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1)) :
    distinctCount enc p < distinctCount enc m := by
  have h1 := distinctCount_mono enc hp
  rw [distinctCount_succ_of_start hs] at h1
  omega

/-- Nibbles that are monotone at adjacent positions are monotone across the whole part
range. -/
theorem sigNib_le_of_le {enc m : ℕ}
    (hmono : ∀ p < m, 0 < p → sigNib enc (p - 1) ≤ sigNib enc p) {a b : ℕ} (hab : a ≤ b) :
    b < m → sigNib enc a ≤ sigNib enc b := by
  induction b, hab using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ b _ ih =>
    exact fun hbm => (ih (by omega)).trans (by simpa using hmono (b + 1) hbm (by omega))

/-- Distinct-value starts carry distinct nibble values. -/
theorem start_inj {enc m : ℕ}
    (hmono : ∀ p < m, 0 < p → sigNib enc (p - 1) ≤ sigNib enc p) {p q : ℕ}
    (hp : p < m) (hq : q < m)
    (hps : p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1))
    (hqs : q = 0 ∨ sigNib enc q ≠ sigNib enc (q - 1))
    (hval : sigNib enc p = sigNib enc q) : p = q := by
  have key : ∀ a b : ℕ, a < b → b < m → (b = 0 ∨ sigNib enc b ≠ sigNib enc (b - 1)) →
      sigNib enc a < sigNib enc b := fun a b hab hbm hbs => by
    have h1 : sigNib enc a ≤ sigNib enc (b - 1) := sigNib_le_of_le hmono (by omega) (by omega)
    have h2 := hmono b hbm (by omega)
    have h3 := hbs.resolve_left (by omega : ¬ b = 0)
    omega
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact absurd hval (Nat.ne_of_lt (key p q h hq hqs))
  · exact h
  · exact absurd hval.symm (Nat.ne_of_lt (key q p h hp hps))

/-! ### The five erase slots of one row -/

private theorem slotUsed_zero : slotUsed 0 = false := by decide

/-- Slot `4` of a checked signature row is the identity slot. -/
theorem RowFacts.slotId {S maxNib sigEnc eraseEnc g enc m : ℕ} (hg : g < 512)
    (hrow : RowFacts S maxNib sigEnc eraseEnc g enc m) : SlotId eraseEnc g := by
  have hv : slotField eraseEnc g 4 = 32 * g + 1 := by
    simp [hrow.slot_id, Nat.shiftLeft_eq, Nat.mul_comm]
  have h1 : ∀ x : ℕ, x &&& 1 = x % 2 := Nat.and_one_is_mod
  have h15 : ∀ x : ℕ, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  have h511 : ∀ x : ℕ, x &&& 511 = x % 512 := fun x => by
    simpa using Nat.and_two_pow_sub_one_eq_mod x 9
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [slotUsed, slotPart2, slotTarget, hv, h1, h15, h511, Nat.shiftRight_eq_div_pow] <;>
    omega

/-- The used slots of a checked row are the identity slot and the distinct-part slots. -/
theorem used_slots_eq {S maxNib sigEnc eraseEnc g enc m : ℕ} (hg : g < 512)
    (hrow : RowFacts S maxNib sigEnc eraseEnc g enc m) :
    {j ∈ Finset.range 5 | slotUsed (slotField eraseEnc g j) = true} =
      insert 4 (Finset.range (distinctCount enc m)) := by
  have hD := hrow.distinct_le
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hj5, hused⟩
    by_contra hcon
    simp only [not_or, Nat.not_lt] at hcon
    simp [hrow.slot_zero j hcon.2 (by omega), slotUsed_zero] at hused
  · rintro (rfl | hj)
    · exact ⟨by omega, (hrow.slotId hg).used⟩
    · obtain ⟨p, hp, hs, hdc⟩ := exists_start_of_lt enc m j hj
      rw [← hdc]
      exact ⟨by omega, (hrow.slot_match p hp hs).used⟩

/-- The gated slot sum of a checked row, as a sum over the distinct parts of its signature
together with `0`. -/
theorem row_sum_eq {S maxNib partBound sigEnc eraseEnc g enc m : ℕ}
    (hrow : RowFacts S maxNib sigEnc eraseEnc g enc m) (hm : m = sigCount enc)
    (hgenc : sigField sigEnc g = enc) (hg512 : g < 512) (hg : g < S)
    (hnib : ∀ p < m, sigNib enc p ≤ partBound)
    (F : ℕ → ℕ) (H : ℕ → ℕ → ℕ)
    (hH : ∀ x2 τ, x2 ≤ partBound → τ < S →
      sigOf sigEnc τ = (sigOf sigEnc g).erase (2 * x2) → H x2 τ = F (2 * x2)) :
    (∑ j ∈ Finset.range 5, if slotUsed (slotField eraseEnc g j) = true then
        H (slotPart2 (slotField eraseEnc g j)) (slotTarget (slotField eraseEnc g j)) else 0) =
      ∑ x ∈ insert 0 (sigOf sigEnc g).toFinset, F x := by
  have hD := hrow.distinct_le
  have hsig : sigOf sigEnc g = decodeSig enc := by rw [sigOf, hgenc]
  have hzero : (0 : ℕ) ∉ decodeSig enc :=
    zero_notMem_decodeSig fun p hp => hrow.nib_pos p (by omega)
  have hslot : ∀ j < distinctCount enc m, ∃ p < m,
      (p = 0 ∨ sigNib enc p ≠ sigNib enc (p - 1)) ∧ distinctCount enc p = j ∧
        SlotMatch S sigEnc eraseEnc g enc j p := by
    intro j hj
    obtain ⟨p, hp, hs, hdc⟩ := exists_start_of_lt enc m j hj
    rw [← hdc]
    exact ⟨p, hp, hs, rfl, hrow.slot_match p hp hs⟩
  rw [← Finset.sum_filter, used_slots_eq hg512 hrow, hsig,
    Finset.sum_insert (by simp only [Finset.mem_range]; omega),
    Finset.sum_insert (by simpa using hzero)]
  have hid := hrow.slotId hg512
  congr 1
  · rw [hid.part2, hid.tgt, hH 0 g (by omega) hg
      (by rw [Nat.mul_zero, hsig, Multiset.erase_of_notMem hzero]), Nat.mul_zero]
  · refine Finset.sum_bij (fun j _ => 2 * slotPart2 (slotField eraseEnc g j)) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨p, hp, hs, hdc, hsm⟩ := hslot j (Finset.mem_range.mp hj)
      rw [hsm.part2, ← distinct_starts_enumerate enc]
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hs⟩, rfl⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨p₁, hp₁, hs₁, hdc₁, hsm₁⟩ := hslot j₁ (Finset.mem_range.mp hj₁)
      obtain ⟨p₂, hp₂, hs₂, hdc₂, hsm₂⟩ := hslot j₂ (Finset.mem_range.mp hj₂)
      rw [hsm₁.part2, hsm₂.part2] at heq
      rw [← hdc₁, ← hdc₂, start_inj hrow.nib_mono hp₁ hp₂ hs₁ hs₂ (by omega)]
    · intro x hx
      rw [← distinct_starts_enumerate enc] at hx
      obtain ⟨p, hpf, hpx⟩ := Finset.mem_image.mp hx
      obtain ⟨hpr, hs⟩ := Finset.mem_filter.mp hpf
      have hp : p < m := by rw [hm]; exact Finset.mem_range.mp hpr
      refine ⟨distinctCount enc p, Finset.mem_range.mpr (distinctCount_lt hp hs), ?_⟩
      rw [(hrow.slot_match p hp hs).part2, hpx]
    · intro j hj
      obtain ⟨p, hp, hs, hdc, hsm⟩ := hslot j (Finset.mem_range.mp hj)
      refine hH _ _ (hsm.part2.trans_le (hnib p hp)) hsm.tgt_lt ?_
      rw [sigOf, hsm.tgt_field, hsig, hsm.part2, decodeSig_eraseAt (by omega)]

end scanLemmas

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.NilEntrySound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Soundness of one identity-free table entry -/


open scoped Nat

namespace PrimeGaps.Gap246

open Finset

/-- The mathematical finite-sum form of the first-order identity-free kernel entry
through an arbitrary predecessor lookup. -/
noncomputable def nilRowValWith (eraseEnc factT : ℕ) (lookup : ℕ → ℕ → ℕ) (s t : ℕ) : ℕ :=
  (∑ j₁ ∈ Finset.range 4,
    if cert246Data.slotUsed (cert246Data.slotField eraseEnc s j₁) = true then
      ∑ j₂ ∈ Finset.range 5,
        if cert246Data.slotUsed (cert246Data.slotField eraseEnc t j₂) = true then
          cert246Data.factAt factT (Nat.shiftLeft
              (cert246Data.slotPart2 (cert246Data.slotField eraseEnc s j₁) +
                cert246Data.slotPart2 (cert246Data.slotField eraseEnc t j₂)) 1) *
          lookup (cert246Data.slotTarget (cert246Data.slotField eraseEnc s j₁))
            (cert246Data.slotTarget (cert246Data.slotField eraseEnc t j₂))
        else 0
    else 0) +
    ∑ j₂ ∈ Finset.range 4,
      if cert246Data.slotUsed (cert246Data.slotField eraseEnc t j₂) = true then
        cert246Data.factAt factT
            (Nat.shiftLeft
              (cert246Data.slotPart2 (cert246Data.slotField eraseEnc t j₂)) 1) *
          lookup s (cert246Data.slotTarget (cert246Data.slotField eraseEnc t j₂))
      else 0

private theorem bool_rec_add (used : Bool) (accumulator value : ℕ) :
    (Bool.rec accumulator (accumulator + value) used : ℕ) =
      accumulator + if used = true then value else 0 := by
  cases used <;> simp

private theorem bool_rec_add_five (used : Bool)
    (accumulator value₀ value₁ value₂ value₃ value₄ : ℕ) :
    (Bool.rec accumulator
        (accumulator + value₀ + value₁ + value₂ + value₃ + value₄) used : ℕ) =
      accumulator + if used = true then value₀ + value₁ + value₂ + value₃ + value₄ else 0 := by
  cases used <;> simp [Nat.add_assoc]

/-- The first-order kernel entry through any lookup is its finite-sum specification. -/
theorem nilEntryWith_eq_nilRowValWith (eraseEnc factT : ℕ) (lookup : ℕ → ℕ → ℕ)
    (s t : ℕ) :
    cert246Data.nilEntryWith eraseEnc factT lookup s t =
      nilRowValWith eraseEnc factT lookup s t := by
  unfold cert246Data.nilEntryWith nilRowValWith
  simp only [Nat.add_eq, Nat.mul_eq, bool_rec_add, bool_rec_add_five, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [Nat.zero_add, Nat.add_assoc]

/-! ## Decoding the five erase slots -/

/-- Adding back the omitted identity pair turns `nilRowValWith` into the full slot sum. -/
private theorem nilRowValWith_add_identity {eraseEnc factT : ℕ}
    {lookup : ℕ → ℕ → ℕ} {s t : ℕ} (hfact0 : cert246Data.factAt factT 0 = 1)
    (hidS : SlotId eraseEnc s) (hidT : SlotId eraseEnc t) :
    nilRowValWith eraseEnc factT lookup s t + lookup s t =
      ∑ j₁ ∈ Finset.range 5,
        if cert246Data.slotUsed (cert246Data.slotField eraseEnc s j₁) = true then
          ∑ j₂ ∈ Finset.range 5,
            if cert246Data.slotUsed (cert246Data.slotField eraseEnc t j₂) = true then
              cert246Data.factAt factT (Nat.shiftLeft
                  (cert246Data.slotPart2 (cert246Data.slotField eraseEnc s j₁) +
                    cert246Data.slotPart2 (cert246Data.slotField eraseEnc t j₂)) 1) *
                lookup (cert246Data.slotTarget (cert246Data.slotField eraseEnc s j₁))
                  (cert246Data.slotTarget (cert246Data.slotField eraseEnc t j₂))
            else 0
        else 0 := by
  have hinner :
      (∑ j₂ ∈ Finset.range 5,
        if cert246Data.slotUsed (cert246Data.slotField eraseEnc t j₂) = true then
          cert246Data.factAt factT (Nat.shiftLeft
              (0 + cert246Data.slotPart2 (cert246Data.slotField eraseEnc t j₂)) 1) *
            lookup s (cert246Data.slotTarget (cert246Data.slotField eraseEnc t j₂))
        else 0) =
      (∑ j₂ ∈ Finset.range 4,
        if cert246Data.slotUsed (cert246Data.slotField eraseEnc t j₂) = true then
          cert246Data.factAt factT
              (Nat.shiftLeft
                (cert246Data.slotPart2 (cert246Data.slotField eraseEnc t j₂)) 1) *
            lookup s (cert246Data.slotTarget (cert246Data.slotField eraseEnc t j₂))
        else 0) +
      lookup s t := by
    rw [Finset.sum_range_succ, hidT.used, hidT.part2, hidT.tgt]
    simp [hfact0]
  conv_rhs => rw [Finset.sum_range_succ]
  simp only [hidS.used, if_true, hidS.part2, hidS.tgt, hinner]
  unfold nilRowValWith
  ac_rfl

/-- A decoded first-order entry through any sound lookup is the identity-free
mathematical transition. -/
theorem nilRowValWith_eq_nilStep {S maxNib partBound sigEnc eraseEnc factT : ℕ}
    {lookup : ℕ → ℕ → ℕ} {state : MomentState} {s t : ℕ}
    (hS : S ≤ 512) (hs : s < S) (ht : t < S)
    (hrows : ∀ row < S, RowFacts S maxNib sigEnc eraseEnc row
      (cert246Data.sigField sigEnc row)
      (cert246Data.sigCount (cert246Data.sigField sigEnc row)))
    (hpart : ∀ row < S, ∀ position < maxNib,
      cert246Data.sigNib (cert246Data.sigField sigEnc row) position ≤ partBound)
    (hfact : ∀ n ≤ 4 * partBound, cert246Data.factAt factT n = n !)
    (hlookup : ∀ first < S, ∀ second < S,
      lookup first second = state (sigOf sigEnc first) (sigOf sigEnc second)) :
    nilRowValWith eraseEnc factT lookup s t =
      nilStep state (sigOf sigEnc s) (sigOf sigEnc t) := by
  have hzero : ∀ row < S, (0 : ℕ) ∉ sigOf sigEnc row := fun row hrow ↦
    zero_notMem_decodeSig fun position hposition ↦ (hrows row hrow).nib_pos position hposition
  have hfull :
      (∑ j₁ ∈ Finset.range 5,
        if cert246Data.slotUsed (cert246Data.slotField eraseEnc s j₁) = true then
          ∑ j₂ ∈ Finset.range 5,
            if cert246Data.slotUsed (cert246Data.slotField eraseEnc t j₂) = true then
              cert246Data.factAt factT (Nat.shiftLeft
                  (cert246Data.slotPart2 (cert246Data.slotField eraseEnc s j₁) +
                    cert246Data.slotPart2 (cert246Data.slotField eraseEnc t j₂)) 1) *
                lookup (cert246Data.slotTarget (cert246Data.slotField eraseEnc s j₁))
                  (cert246Data.slotTarget (cert246Data.slotField eraseEnc t j₂))
            else 0
        else 0) =
      ∑ x ∈ insert 0 (sigOf sigEnc s).toFinset,
        ∑ y ∈ insert 0 (sigOf sigEnc t).toFinset,
          (x + y) ! * state
            ((sigOf sigEnc s).erase x) ((sigOf sigEnc t).erase y) := by
    refine row_sum_eq (hrows s hs) rfl rfl (by omega) hs
      (fun position hposition ↦ hpart s hs position
        (Nat.lt_of_lt_of_le hposition (hrows s hs).count_le))
      (fun x ↦ ∑ y ∈ insert 0 (sigOf sigEnc t).toFinset,
        (x + y) ! * state
          ((sigOf sigEnc s).erase x) ((sigOf sigEnc t).erase y))
      (fun x2 target₁ ↦ ∑ j₂ ∈ Finset.range 5,
        if cert246Data.slotUsed (cert246Data.slotField eraseEnc t j₂) = true then
          cert246Data.factAt factT (Nat.shiftLeft
              (x2 + cert246Data.slotPart2 (cert246Data.slotField eraseEnc t j₂)) 1) *
            lookup target₁ (cert246Data.slotTarget (cert246Data.slotField eraseEnc t j₂))
        else 0) ?_
    intro x2 target₁ hx2 htarget₁ herase₁
    refine row_sum_eq (hrows t ht) rfl rfl (by omega) ht
      (fun position hposition ↦ hpart t ht position
        (Nat.lt_of_lt_of_le hposition (hrows t ht).count_le))
      (fun y ↦ (2 * x2 + y) ! * state
        ((sigOf sigEnc s).erase (2 * x2)) ((sigOf sigEnc t).erase y))
      (fun y2 target₂ ↦ cert246Data.factAt factT (Nat.shiftLeft (x2 + y2) 1) *
        lookup target₁ target₂) ?_
    intro y2 target₂ hy2 htarget₂ herase₂
    rw [(by simp [Nat.shiftLeft_eq]; ring :
      Nat.shiftLeft (x2 + y2) 1 = 2 * x2 + 2 * y2),
      hfact (2 * x2 + 2 * y2) (by omega),
      hlookup target₁ htarget₁ target₂ htarget₂, herase₁, herase₂]
  have hadd := nilRowValWith_add_identity (lookup := lookup)
    (by simpa using hfact 0 (Nat.zero_le _)) ((hrows s hs).slotId (by omega))
      ((hrows t ht).slotId (by omega))
  rw [hlookup s hs t ht, hfull, fullStep_eq_add_nilStep state (hzero s hs) (hzero t ht)] at hadd
  omega

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.TableSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Soundness of the packed triangular-table checks -/


namespace PrimeGaps.Gap246

/-- Entries preceding row `t + j` in a triangular walk beginning at row `t`. -/
def rowsBase (t j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (t + i + 1)

/-- Splitting the first row off a triangular walk. -/
theorem rowsBase_succ (t j : ℕ) : rowsBase t (j + 1) = t + 1 + rowsBase (t + 1) j :=
  sum_range_head (· + 1) t j

/-- Triangular row bases add along a split of the row index. -/
theorem rowsBase_add (t j : ℕ) : rowsBase 0 (t + j) = rowsBase 0 t + rowsBase t j := by
  simp [rowsBase, Finset.sum_range_add]

/-- The number of entries preceding triangular row `j`. -/
theorem rowsBase_zero (j : ℕ) : rowsBase 0 j = j * (j + 1) / 2 := by
  have hsum : rowsBase 0 j = ∑ i ∈ Finset.range (j + 1), i := by
    simp [rowsBase, Finset.sum_range_succ']
  rw [hsum, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

private theorem rowsBase_shift (idx t j s : ℕ) :
    idx + (t + 1) + rowsBase (t + 1) j + s = idx + rowsBase t (j + 1) + s := by
  rw [rowsBase_succ]
  omega

private theorem window_cons {P : ℕ → ℕ → Prop} {C : ℕ → Prop} {s idx count : ℕ}
    (head : P s idx) (tail : ∀ j < count, P (s + 1 + j) (idx + 1 + j))
    (continuation : C (idx + 1 + count)) :
    (∀ j < count + 1, P (s + j) (idx + j)) ∧ C (idx + (count + 1)) := by
  refine ⟨fun j hj ↦ ?_, by rwa [(by omega : idx + (count + 1) = idx + 1 + count)]⟩
  rcases j with _ | j
  · simpa using head
  · simpa [(by omega : s + (j + 1) = s + 1 + j),
      (by omega : idx + (j + 1) = idx + 1 + j)] using tail j (by omega)

private theorem scanCur1_sound (check : ℕ → ℕ → ℕ → Bool) (next : ℕ → ℕ → ℕ)
    (cursor : ℕ → ℕ) (hnext : ∀ i, next i (cursor i) = cursor (i + 1))
    (continuation : ℕ → ℕ → Bool) : ∀ count s idx : ℕ,
      Nat.rec
        (fun _ idx' current ↦ continuation idx' current)
        (fun _ inductionHypothesis s' idx' current ↦
          Bool.rec false
            (inductionHypothesis s'.succ idx'.succ (next idx' current))
            (check s' idx' current))
        count s idx (cursor idx) = true →
      (∀ j < count, check (s + j) (idx + j) (cursor (idx + j)) = true) ∧
        continuation (idx + count) (cursor (idx + count)) = true
  | 0, _, _, h => ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), h⟩
  | count + 1, s, idx, h => by
      dsimp only at h
      rw [hnext idx] at h
      rcases hcheck : check s idx (cursor idx) with _ | _
      · simp [hcheck] at h
      · rw [hcheck] at h
        obtain ⟨hall, hcontinuation⟩ :=
          scanCur1_sound check next cursor hnext continuation count s.succ idx.succ h
        exact window_cons (P := fun a b ↦ check a b (cursor b) = true)
          (C := fun b ↦ continuation b (cursor b) = true) hcheck hall hcontinuation

private theorem rowsCur1_sound {row : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → Bool}
    {property : ℕ → ℕ → ℕ → Prop} {cursor : ℕ → ℕ}
    (hrow : ∀ (continuation : ℕ → ℕ → ℕ → Bool) (t idx : ℕ),
      row continuation t idx (cursor idx) = true →
      (∀ s ≤ t, property t s (idx + s)) ∧
        continuation (t + 1) (idx + (t + 1)) (cursor (idx + (t + 1))) = true) :
    ∀ count t idx : ℕ,
      Nat.rec
        (fun _ _ _ ↦ true)
        (fun _ inductionHypothesis t' idx' current ↦
          row inductionHypothesis t' idx' current)
        count t idx (cursor idx) = true →
      ∀ j < count, ∀ s ≤ t + j,
        property (t + j) s (idx + rowsBase t j + s)
  | 0, _, _, _ => fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | count + 1, t, idx, h => by
      intro j hj s hs
      obtain ⟨hentry, hrest⟩ := hrow _ t idx h
      rcases j with _ | j
      · simpa [rowsBase] using hentry s (by omega)
      · have result := rowsCur1_sound hrow count t.succ (idx + t.succ) hrest j
          (Nat.lt_of_succ_lt_succ hj) s (by omega)
        rwa [rowsBase_shift, (by omega : t + 1 + j = t + (j + 1))] at result

/-- The shifted packed leaf containing the field at table index `i`. -/
noncomputable def cursorAt (cs pmask width : ℕ) (tree : Lean.RArray ℕ) (i : ℕ) : ℕ :=
  (tree.get (i.shiftRight cs)).shiftRight (width * (i.land pmask))

/-- A packed table entry is the masked field of the cursor sitting at its index. -/
theorem treeAt_cursorAt (cs pmask width mask : ℕ) (tree : Lean.RArray ℕ) (i : ℕ) :
    cert246Data.treeAt cs pmask width mask tree i =
      (cursorAt cs pmask width tree i).land mask := by
  simp only [cert246Data.treeAt, cert246Data.eagerAt_eq]
  rfl

private theorem shiftRight_shiftRight_TableSound (x a b : ℕ) :
    (x.shiftRight a).shiftRight b = x.shiftRight (a + b) :=
  (Nat.shiftRight_add x a b).symm

/-- Advancing a packed cursor either shifts within its leaf or loads the next leaf. -/
theorem cursorAt_next {cs pmask width : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (i : ℕ) :
    (Bool.rec ((cursorAt cs pmask width tree i).shiftRight width) (tree.get (i.succ.shiftRight cs))
      ((i.land pmask).beq pmask) : ℕ) = cursorAt cs pmask width tree (i + 1) := by
  have hpositive : 0 < 2 ^ cs := Nat.two_pow_pos cs
  obtain rfl : pmask = 2 ^ cs - 1 := by omega
  have hland : ∀ x : ℕ, x.land (2 ^ cs - 1) = x % 2 ^ cs := (Nat.and_two_pow_sub_one_eq_mod · cs)
  have hshift : ∀ x : ℕ, x.shiftRight cs = x / 2 ^ cs := (Nat.shiftRight_eq_div_pow · cs)
  have hdecompose : 2 ^ cs * (i / 2 ^ cs) + i % 2 ^ cs = i := Nat.div_add_mod i (2 ^ cs)
  have hlt : i % 2 ^ cs < 2 ^ cs := Nat.mod_lt i hpositive
  unfold cursorAt
  rcases hboundary : (i.land (2 ^ cs - 1)).beq (2 ^ cs - 1) with _ | _
  · have hne : i % 2 ^ cs ≠ 2 ^ cs - 1 := hland i ▸ Nat.ne_of_beq_eq_false hboundary
    have hsmall : i % 2 ^ cs + 1 < 2 ^ cs := by omega
    have hsucc : i + 1 = 2 ^ cs * (i / 2 ^ cs) + (i % 2 ^ cs + 1) := by omega
    simp only [hshift, hland, hsucc, Nat.mul_add_mod, Nat.mul_add_div hpositive,
      Nat.mod_eq_of_lt hsmall, Nat.div_eq_of_lt hsmall, Nat.add_zero]
    exact shiftRight_shiftRight_TableSound _ _ _
  · have heq : i % 2 ^ cs = 2 ^ cs - 1 := hland i ▸ Nat.eq_of_beq_eq_true hboundary
    have hsucc : i + 1 = 2 ^ cs * (i / 2 ^ cs + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmod : (i + 1) % 2 ^ cs = 0 := by rw [hsucc]; exact Nat.mul_mod_right _ _
    simp only [hland, hmod]
    rfl

private noncomputable def tableRow (cs pmask width mask : ℕ) (tree : Lean.RArray ℕ)
    (expected : ℕ → ℕ → ℕ) (continuation : ℕ → ℕ → ℕ → Bool)
    (t idx current : ℕ) : Bool :=
  Nat.rec
    (fun _ idx' current' ↦ continuation t.succ idx' current')
    (fun _ inductionHypothesis s idx' current' ↦
      Bool.rec false
        (inductionHypothesis s.succ idx'.succ
          (Bool.rec (current'.shiftRight width) (tree.get (idx'.succ.shiftRight cs))
            ((idx'.land pmask).beq pmask)))
        ((current'.land mask).beq (expected s t)))
    t.succ 0 idx current

private noncomputable def tableRows (cs pmask width mask : ℕ) (tree : Lean.RArray ℕ)
    (expected : ℕ → ℕ → ℕ) (count t idx current : ℕ) : Bool :=
  Nat.rec
    (fun _ _ _ ↦ true)
    (fun _ inductionHypothesis t' idx' current' ↦
      tableRow cs pmask width mask tree expected inductionHypothesis t' idx' current')
    count t idx current

private theorem tableRow_sound {cs pmask width mask : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (expected : ℕ → ℕ → ℕ) (continuation : ℕ → ℕ → ℕ → Bool)
    (t idx : ℕ)
    (h : tableRow cs pmask width mask tree expected continuation t idx
      (cursorAt cs pmask width tree idx) = true) :
    (∀ s ≤ t, cert246Data.treeAt cs pmask width mask tree (idx + s) = expected s t) ∧
      continuation (t + 1) (idx + (t + 1))
        (cursorAt cs pmask width tree (idx + (t + 1))) = true := by
  unfold tableRow at h
  obtain ⟨hall, hcontinuation⟩ := scanCur1_sound _ _
    (cursorAt cs pmask width tree) (cursorAt_next hpmask) _ t.succ 0 idx h
  refine ⟨fun s hs ↦ ?_, hcontinuation⟩
  rw [treeAt_cursorAt]
  simpa only [Nat.zero_add] using Nat.eq_of_beq_eq_true (hall s (Nat.lt_succ_of_le hs))

private theorem tableRows_sound {cs pmask width mask : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (expected : ℕ → ℕ → ℕ) (count t idx : ℕ)
    (h : tableRows cs pmask width mask tree expected count t idx
      (cursorAt cs pmask width tree idx) = true) :
    ∀ j < count, ∀ s ≤ t + j,
      cert246Data.treeAt cs pmask width mask tree (idx + rowsBase t j + s) =
        expected s (t + j) := by
  unfold tableRows at h
  exact rowsCur1_sound
    (row := tableRow cs pmask width mask tree expected)
    (property := fun t' s' i ↦
      cert246Data.treeAt cs pmask width mask tree i = expected s' t')
    (cursor := cursorAt cs pmask width tree)
    (fun continuation t' idx' hrow ↦
      tableRow_sound hpmask expected continuation t' idx' hrow)
    count t idx h

private noncomputable def guardedRows (active : ℕ → ℕ → Bool) (check : ℕ → ℕ → ℕ → Bool)
    (count t idx : ℕ) : Bool :=
  Nat.rec
    (fun _ _ ↦ true)
    (fun _ inductionHypothesis t' idx' ↦
      Nat.rec
        (fun _ nextIdx ↦ inductionHypothesis t'.succ nextIdx)
        (fun _ rowHypothesis s nextIdx ↦
          Bool.rec (rowHypothesis s.succ nextIdx.succ)
            (Bool.rec false (rowHypothesis s.succ nextIdx.succ) (check s t' nextIdx))
            (active s t'))
        t'.succ 0 idx')
    count t idx

private theorem guardedScan_sound (active : ℕ → Bool) (check : ℕ → ℕ → Bool)
    (continuation : ℕ → Bool) :
    ∀ count s idx,
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
        (fun _ idx' ↦ continuation idx')
        (fun _ inductionHypothesis s' idx' ↦
          Bool.rec (inductionHypothesis s'.succ idx'.succ)
            (Bool.rec false (inductionHypothesis s'.succ idx'.succ) (check s' idx'))
            (active s'))
        count s idx = true →
      (∀ j < count, active (s + j) = true → check (s + j) (idx + j) = true) ∧
        continuation (idx + count) = true
  | 0, _, _, h => ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), h⟩
  | count + 1, s, idx, h => by
      dsimp only at h
      obtain ⟨hhead, hall, hcontinuation⟩ :
          (active s = true → check s idx = true) ∧
          (∀ j < count, active (s.succ + j) = true → check (s.succ + j) (idx.succ + j) = true) ∧
          continuation (idx.succ + count) = true := by
        rcases hactive : active s with _ | _
        · rw [hactive] at h
          exact ⟨by simp, guardedScan_sound active check continuation count s.succ idx.succ h⟩
        · rw [hactive] at h
          rcases Bool.eq_false_or_eq_true (check s idx) with hcheck | hcheck
          · rw [hcheck] at h
            exact ⟨fun _ ↦ hcheck,
              guardedScan_sound active check continuation count s.succ idx.succ h⟩
          · simp [hcheck] at h
      refine ⟨fun j hj hjactive ↦ ?_, by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 count] using hcontinuation⟩
      rcases j with _ | j
      · simpa using hhead (by simpa using hjactive)
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j] using
          hall j (by omega) (by
            simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j] using hjactive)

private theorem guardedRow_sound (active : ℕ → ℕ → Bool) (check : ℕ → ℕ → ℕ → Bool)
    (continuation : ℕ → ℕ → Bool) (t idx : ℕ)
    (h : Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
      (fun _ nextIdx ↦ continuation t.succ nextIdx)
      (fun _ inductionHypothesis s nextIdx ↦
        Bool.rec (inductionHypothesis s.succ nextIdx.succ)
          (Bool.rec false (inductionHypothesis s.succ nextIdx.succ) (check s t nextIdx))
          (active s t))
      t.succ 0 idx = true) :
    (∀ s ≤ t, active s t = true → check s t (idx + s) = true) ∧
      continuation t.succ (idx + t.succ) = true := by
  obtain ⟨hall, hcontinuation⟩ :=
    guardedScan_sound (fun s ↦ active s t) (fun s i ↦ check s t i)
      (continuation t.succ) t.succ 0 idx h
  exact ⟨fun s hs ↦ by simpa using hall s (by omega), by simpa using hcontinuation⟩

private theorem guardedRows_sound (active : ℕ → ℕ → Bool) (check : ℕ → ℕ → ℕ → Bool) :
    ∀ count t idx, guardedRows active check count t idx = true →
      ∀ j < count, ∀ s ≤ t + j,
        active s (t + j) = true → check s (t + j) (idx + rowsBase t j + s) = true
  | 0, _, _, _ => fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | count + 1, t, idx, h => by
      unfold guardedRows at h
      dsimp only at h
      obtain ⟨hrow, hrest⟩ := guardedRow_sound active check
        (fun nextT nextIdx ↦ guardedRows active check count nextT nextIdx) t idx h
      intro j hj s hs hactive
      rcases j with _ | j
      · simpa [rowsBase] using hrow s hs hactive
      · have hactive' : active s (t.succ + j) = true := by
          simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j] using hactive
        have result := guardedRows_sound active check count t.succ (idx + t.succ) hrest
          j (by omega) s (by omega) hactive'
        rwa [rowsBase_shift, (by omega : t + 1 + j = t + (j + 1))] at result

/-- The unordered triangular index is symmetric. -/
theorem triIdx_comm (s t : ℕ) : cert246Data.triIdx s t = cert246Data.triIdx t s := by
  unfold cert246Data.triIdx
  rcases Nat.lt_trichotomy s t with h | rfl | h
  · have hst : Nat.ble (Nat.succ s) t = true := Nat.ble_eq.mpr h
    have hts : Nat.ble (Nat.succ t) s = false := by
      simpa only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] using Nat.not_le.mpr (Nat.lt_succ_of_lt h)
    rw [hst, hts]
  · rfl
  · have hts : Nat.ble (Nat.succ t) s = true := Nat.ble_eq.mpr h
    have hst : Nat.ble (Nat.succ s) t = false := by
      simpa only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] using Nat.not_le.mpr (Nat.lt_succ_of_lt h)
    rw [hst, hts]

/-- On or below the diagonal, `triIdx` is the ordinary triangular row offset. -/
theorem triIdx_eq {s t : ℕ} (h : s ≤ t) : cert246Data.triIdx s t = rowsBase 0 t + s := by
  unfold cert246Data.triIdx
  have hcompare : Nat.ble (Nat.succ t) s = false := by
    simpa only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] using Nat.not_le.mpr (Nat.lt_succ_of_le h)
  rw [hcompare, rowsBase_zero]
  rfl

/-- A successful base block identifies all of its level-zero table entries. -/
theorem nilBaseCheck_sound {cs pmask width mask sigEnc : ℕ} {tree : Lean.RArray ℕ}
    {tLo tHi idx0 : ℕ} (hpmask : pmask + 1 = 2 ^ cs)
    (hidx : idx0 = rowsBase 0 tLo)
    (h : cert246Data.nilBaseCheck cs pmask width mask sigEnc tree tLo tHi idx0 = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      cert246Data.treeAt cs pmask width mask tree (cert246Data.triIdx s t) =
        if cert246Data.sigField sigEnc s = 0 ∧
            cert246Data.sigField sigEnc t = 0 then 1 else 0 := by
  let expected : ℕ → ℕ → ℕ := fun s t ↦
    Bool.rec 0 1 (Bool.and'
      (Nat.beq (cert246Data.sigField sigEnc s) 0)
      (Nat.beq (cert246Data.sigField sigEnc t) 0))
  change tableRows cs pmask width mask tree expected (tHi - tLo) tLo idx0
    (cursorAt cs pmask width tree idx0) = true at h
  intro t hlow hhigh s hst
  have hentry := tableRows_sound hpmask expected (tHi - tLo) tLo idx0 h
    (t - tLo) (by omega) s (by omega)
  rw [(by omega : tLo + (t - tLo) = t), hidx] at hentry
  rw [triIdx_eq hst, (by omega : t = tLo + (t - tLo)), rowsBase_add,
    (by omega : tLo + (t - tLo) = t), hentry]
  unfold expected
  rcases hs : (cert246Data.sigField sigEnc s).beq 0 with _ | _ <;>
    rcases ht : (cert246Data.sigField sigEnc t).beq 0 with _ | _ <;>
      simp_all [Nat.eq_of_beq_eq_true, Nat.ne_of_beq_eq_false]

/-- A successful transition block identifies every checked entry with the first-order
identity-free recurrence, or with zero outside that level's support. -/
theorem nilStepCheck_sound {tri cs pmask width mask sigEnc eraseEnc factT level : ℕ}
    {tree : Lean.RArray ℕ} {tLo tHi idx0 : ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (hidx : idx0 = rowsBase 0 tLo)
    (h : cert246Data.nilStepCheck tri cs pmask width mask sigEnc eraseEnc factT level tree
      tLo tHi idx0 = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      cert246Data.treeAt cs pmask width mask tree
          (level * tri + cert246Data.triIdx s t) =
        Bool.rec 0
          (cert246Data.nilEntry tri cs pmask width mask eraseEnc factT level tree s t)
          (cert246Data.nilActive level
            (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
              cert246Data.sigCount (cert246Data.sigField sigEnc t))) := by
  let expected : ℕ → ℕ → ℕ := fun s t ↦
    Bool.rec 0
      (cert246Data.nilEntry tri cs pmask width mask eraseEnc factT level tree s t)
      (cert246Data.nilActive level
        (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
          cert246Data.sigCount (cert246Data.sigField sigEnc t)))
  change tableRows cs pmask width mask tree expected (tHi - tLo) tLo
    (level * tri + idx0) (cursorAt cs pmask width tree (level * tri + idx0)) = true at h
  intro t hlow hhigh s hst
  have hentry := tableRows_sound hpmask expected (tHi - tLo) tLo (level * tri + idx0) h
    (t - tLo) (by omega) s (by omega)
  rw [(by omega : tLo + (t - tLo) = t), hidx] at hentry
  rw [triIdx_eq hst, (by omega : t = tLo + (t - tLo)), rowsBase_add,
    (by omega : tLo + (t - tLo) = t)]
  simpa only [Nat.add_assoc] using hentry

/-- A successful independently packed base block identifies all of its entries. -/
theorem nilBaseLevelsCheck_sound {sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ}
    {trees : Lean.RArray (Lean.RArray ℕ)} {tLo tHi idx0 : ℕ}
    (hgeometry : pmasks.get 0 + 1 = 2 ^ shifts.get 0)
    (hidx : idx0 = rowsBase 0 tLo)
    (h : cert246Data.nilBaseLevelsCheck sigEnc shifts pmasks widths masks trees
      tLo tHi idx0 = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      cert246Data.nilLevelAt shifts pmasks widths masks trees 0
          (cert246Data.triIdx s t) =
        if cert246Data.sigField sigEnc s = 0 ∧
            cert246Data.sigField sigEnc t = 0 then 1 else 0 := by
  unfold cert246Data.nilBaseLevelsCheck at h
  unfold cert246Data.nilLevelAt
  exact nilBaseCheck_sound hgeometry hidx h

/-- A successful two-tree transition block identifies every entry in the generic support
of that level. -/
theorem nilStepTreesCheck_sound
    {currentShift currentPmask currentWidth currentMask previousShift previousPmask
      previousWidth previousMask sigEnc eraseEnc factT level : ℕ}
    {currentTree previousTree : Lean.RArray ℕ} {tLo tHi idx0 : ℕ}
    (hidx : idx0 = rowsBase 0 tLo)
    (h : cert246Data.nilStepTreesCheck currentShift currentPmask currentWidth currentMask
      previousShift previousPmask previousWidth previousMask sigEnc eraseEnc factT level
      currentTree previousTree tLo tHi idx0 = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      Bool.rec (motive := fun _ ↦ Nat) 0
          (cert246Data.treeAt currentShift currentPmask currentWidth currentMask currentTree
            (cert246Data.triIdx s t))
          (cert246Data.nilActive level
            (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
              cert246Data.sigCount (cert246Data.sigField sigEnc t))) =
        Bool.rec (motive := fun _ ↦ Nat) 0
          (cert246Data.nilTreeEntry sigEnc eraseEnc factT level previousShift previousPmask
            previousWidth previousMask previousTree s t)
          (cert246Data.nilActive level
            (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
              cert246Data.sigCount (cert246Data.sigField sigEnc t))) := by
  let active : ℕ → ℕ → Bool := fun s t ↦ cert246Data.nilActive level
    (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
      cert246Data.sigCount (cert246Data.sigField sigEnc t))
  let check : ℕ → ℕ → ℕ → Bool := fun s t index ↦ Nat.beq
    (cert246Data.treeAt currentShift currentPmask currentWidth currentMask currentTree index)
    (cert246Data.nilTreeEntry sigEnc eraseEnc factT level previousShift previousPmask
      previousWidth previousMask previousTree s t)
  unfold cert246Data.nilStepTreesCheck at h
  change guardedRows active check (tHi - tLo) tLo idx0 = true at h
  intro t hlow hhigh s hst
  change Bool.rec (motive := fun _ ↦ Nat) 0
      (cert246Data.treeAt currentShift currentPmask currentWidth currentMask currentTree
        (cert246Data.triIdx s t)) (active s t) =
    Bool.rec (motive := fun _ ↦ Nat) 0
      (cert246Data.nilTreeEntry sigEnc eraseEnc factT level previousShift previousPmask
        previousWidth previousMask previousTree s t) (active s t)
  rcases hactive : active s t with _ | _
  · rfl
  · have hactive' : active s (tLo + (t - tLo)) = true := by
      rwa [Nat.add_sub_of_le hlow]
    have hentry := guardedRows_sound active check (tHi - tLo) tLo idx0 h
      (t - tLo) (by omega) s (by omega) hactive'
    rw [(by omega : tLo + (t - tLo) = t), hidx] at hentry
    unfold check at hentry
    rw [show rowsBase 0 tLo + rowsBase tLo (t - tLo) + s = cert246Data.triIdx s t by
      rw [← rowsBase_add, Nat.add_sub_of_le hlow, triIdx_eq hst]] at hentry
    exact Nat.eq_of_beq_eq_true hentry

/-- A successful result block identifies each packed output pair with its reconstruction
from the nilpotent table. -/
theorem nilResultCheck_sound
    {tri cs pmask width mask outWidth pairCs pairPmask pairWidth pairMask dimension maxLevel
      sigEnc : ℕ} {tree resultTree : Lean.RArray ℕ} {tLo tHi idx0 : ℕ}
    (hpairPmask : pairPmask + 1 = 2 ^ pairCs) (hidx : idx0 = rowsBase 0 tLo)
    (h : cert246Data.nilResultCheck tri cs pmask width mask outWidth pairCs pairPmask
      pairWidth pairMask dimension maxLevel sigEnc tree resultTree tLo tHi idx0 = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      cert246Data.treeAt pairCs pairPmask pairWidth pairMask resultTree
          (cert246Data.triIdx s t) =
        cert246Data.nilMomentPair tri cs pmask width mask outWidth dimension maxLevel
          sigEnc tree s t := by
  let expected : ℕ → ℕ → ℕ := fun s t ↦
    cert246Data.nilMomentPair tri cs pmask width mask outWidth dimension maxLevel
      sigEnc tree s t
  change tableRows pairCs pairPmask pairWidth pairMask resultTree expected
    (tHi - tLo) tLo idx0 (cursorAt pairCs pairPmask pairWidth resultTree idx0) = true at h
  intro t hlow hhigh s hst
  have hentry := tableRows_sound hpairPmask expected (tHi - tLo) tLo idx0 h
    (t - tLo) (by omega) s (by omega)
  rw [(by omega : tLo + (t - tLo) = t), hidx] at hentry
  rw [triIdx_eq hst, (by omega : t = tLo + (t - tLo)), rowsBase_add,
    (by omega : tLo + (t - tLo) = t)]
  exact hentry

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.LadderSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-! # Soundness of the nilpotent moment ladder -/


open scoped Nat

namespace PrimeGaps.Gap246

open Finset

/-! ## Symmetry and decoding -/

/-- The identity-free transition preserves symmetry of the moment state. -/
theorem nilStep_comm (state : MomentState)
    (hstate : ∀ left right, state left right = state right left) (left right : Multiset ℕ) :
    nilStep state left right = nilStep state right left := by
  have hright :
      (∑ y ∈ right.toFinset, y ! * state left (right.erase y)) =
        ∑ y ∈ right.toFinset, y ! * state (right.erase y) left :=
    Finset.sum_congr rfl fun y _ ↦ by rw [hstate left (right.erase y)]
  have hleft :
      (∑ x ∈ left.toFinset, x ! * state (left.erase x) right) =
        ∑ x ∈ left.toFinset, x ! * state right (left.erase x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hstate (left.erase x) right]
  have hcross :
      (∑ x ∈ left.toFinset, ∑ y ∈ right.toFinset,
        (x + y) ! * state (left.erase x) (right.erase y)) =
      ∑ y ∈ right.toFinset, ∑ x ∈ left.toFinset,
        (y + x) ! * state (right.erase y) (left.erase x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [Nat.add_comm, hstate (left.erase x) (right.erase y)]
  unfold nilStep
  simp only [Finset.sum_add_distrib]
  rw [hright, hleft, hcross]
  ac_rfl

/-- Every nilpotent level is symmetric in its two signatures. -/
theorem nilMoment_comm : ∀ level (left right : Multiset ℕ),
    nilMoment level left right = nilMoment level right left
  | 0, left, right => by
      simp [nilMoment, nilBase, and_comm]
  | level + 1, left, right => by
      simpa only [nilMoment_succ] using
        nilStep_comm (nilMoment level) (nilMoment_comm level) left right

/-- The decoded signature cardinality is the count nibble in its packed field. -/
theorem sigOf_card (sigEnc row : ℕ) :
    (sigOf sigEnc row).card =
      cert246Data.sigCount (cert246Data.sigField sigEnc row) := by
  rw [sigOf, decodeSig_eq_map]
  simp

private theorem land_fifteen_LadderSound (x : ℕ) : Nat.land x 15 = x % 16 :=
  Nat.and_two_pow_sub_one_eq_mod x 4

private theorem sigCount_eq_mod_LadderSound (enc : ℕ) : cert246Data.sigCount enc = enc % 16 :=
  land_fifteen_LadderSound enc

private theorem sigNib_eq_div (enc position : ℕ) :
    cert246Data.sigNib enc position = enc / 2 ^ (4 * (position + 1)) % 16 := by
  unfold cert246Data.sigNib
  rw [land_fifteen_LadderSound]
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

private theorem eq_zero_of_nibbles_zero : ∀ count value : ℕ,
    value < 2 ^ (4 * count) →
    (∀ position < count, value / 2 ^ (4 * position) % 16 = 0) → value = 0 := by
  intro count
  induction count with
  | zero => exact fun value hvalue _ ↦ by simpa using hvalue
  | succ count inductionHypothesis =>
      intro value hvalue hnibble
      have hpower : (2 : ℕ) ^ (4 * (count + 1)) = 16 * 2 ^ (4 * count) := by ring
      have hzero : value % 16 = 0 := by simpa using hnibble 0 (by omega)
      have hquotient := inductionHypothesis (value / 16) (by omega) fun position hposition ↦ by
        rw [Nat.div_div_eq_div_mul,
          (by ring : (16 : ℕ) * 2 ^ (4 * position) = 2 ^ (4 * (position + 1)))]
        exact hnibble (position + 1) (by omega)
      omega

/-- A checked packed signature field is zero exactly when its decoded signature is empty. -/
theorem sigOf_eq_zero_iff {S maxNib sigEnc eraseEnc row enc count : ℕ}
    (hrow : RowFacts S maxNib sigEnc eraseEnc row enc count)
    (hcount : count = cert246Data.sigCount enc)
    (hfield : cert246Data.sigField sigEnc row = enc)
    (hbound : enc < 2 ^ (4 * (maxNib + 1))) :
    sigOf sigEnc row = 0 ↔ cert246Data.sigField sigEnc row = 0 := by
  rw [sigOf, hfield]
  constructor
  · intro hdecode
    have hempty : cert246Kernel.decodeSig enc = 0 := hdecode
    rw [decodeSig_eq_map, Multiset.coe_eq_zero, List.map_eq_nil_iff,
      List.range_eq_nil] at hempty
    exact eq_zero_of_nibbles_zero (maxNib + 1) enc hbound fun position hposition ↦ by
      rcases position with _ | position
      · simpa [← sigCount_eq_mod_LadderSound] using hempty
      · rw [← sigNib_eq_div]
        exact hrow.nib_zero position (by omega) (by omega)
  · intro hzero
    rw [hzero]
    simp [decodeSig_eq_map, sigCount_eq_mod_LadderSound]

/-! ## The checked ladder -/

/-- Soundness of a nilpotent ladder whose levels are packed independently. -/
theorem nilLevelLadder_sound
    {S maxNib partBound sigEnc eraseEnc factT lastLevel : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ}
    {trees : Lean.RArray (Lean.RArray ℕ)} (hS : S ≤ 512)
    (hrows : ∀ row < S, RowFacts S maxNib sigEnc eraseEnc row
      (cert246Data.sigField sigEnc row)
      (cert246Data.sigCount (cert246Data.sigField sigEnc row)))
    (hencoding : ∀ row < S,
      cert246Data.sigField sigEnc row < 2 ^ (4 * (maxNib + 1)))
    (hpart : ∀ row < S, ∀ position < maxNib,
      cert246Data.sigNib (cert246Data.sigField sigEnc row) position ≤ partBound)
    (hfactorial : ∀ n ≤ 4 * partBound,
      cert246Data.factAt factT n = n !)
    (hbase : ∀ t < S, ∀ s ≤ t,
      cert246Data.nilLevelAt shifts pmasks widths masks trees 0
          (cert246Data.triIdx s t) =
        if cert246Data.sigField sigEnc s = 0 ∧
            cert246Data.sigField sigEnc t = 0 then 1 else 0)
    (hstep : ∀ level, 0 < level → level ≤ lastLevel → ∀ t < S, ∀ s ≤ t,
      let active := cert246Data.nilActive level
        (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
          cert246Data.sigCount (cert246Data.sigField sigEnc t))
      Bool.rec (motive := fun _ ↦ ℕ) 0
          (cert246Data.nilLevelAt shifts pmasks widths masks trees level
          (cert246Data.triIdx s t)) active =
        Bool.rec (motive := fun _ ↦ ℕ) 0
          (cert246Data.nilLevelEntry sigEnc eraseEnc factT level
          shifts pmasks widths masks trees s t) active) :
    ∀ level ≤ lastLevel, ∀ t < S, ∀ s ≤ t,
      Bool.rec (motive := fun _ ↦ ℕ) 0
          (cert246Data.nilLevelAt shifts pmasks widths masks trees level
          (cert246Data.triIdx s t))
        (cert246Data.nilActive level
          (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
            cert246Data.sigCount (cert246Data.sigField sigEnc t))) =
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t) := by
  intro level
  induction level with
  | zero =>
      intro _ t ht s hst
      rw [hbase t ht s hst]
      simp only [nilMoment, pow_zero, AddMonoid.End.one_apply, nilBase]
      have hszero := sigOf_eq_zero_iff (hrows s (by omega)) rfl rfl
        (hencoding s (by omega))
      have htzero := sigOf_eq_zero_iff (hrows t ht) rfl rfl (hencoding t ht)
      simp only [hszero, htzero]
      by_cases hzero : cert246Data.sigField sigEnc s = 0 ∧
          cert246Data.sigField sigEnc t = 0
      · change cert246Data.sigField sigEnc s = 0 ∧ cert246Data.sigField sigEnc t = 0 at hzero
        have hactive : cert246Data.nilActive 0
            (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
              cert246Data.sigCount (cert246Data.sigField sigEnc t)) = true := by
          rw [hzero.1, hzero.2]
          rfl
        simp only [hactive]
      · have hcount : 0 < cert246Data.sigCount (cert246Data.sigField sigEnc s) +
            cert246Data.sigCount (cert246Data.sigField sigEnc t) := by
          by_contra hnot
          have hsum : cert246Data.sigCount (cert246Data.sigField sigEnc s) +
              cert246Data.sigCount (cert246Data.sigField sigEnc t) = 0 := by omega
          obtain ⟨hsCount, htCount⟩ := Nat.add_eq_zero_iff.mp hsum
          have hsEmpty : sigOf sigEnc s = 0 := Multiset.card_eq_zero.mp (by
            simpa only [sigOf_card] using hsCount)
          have htEmpty : sigOf sigEnc t = 0 := Multiset.card_eq_zero.mp (by
            simpa only [sigOf_card] using htCount)
          exact hzero ⟨hszero.mp hsEmpty, htzero.mp htEmpty⟩
        change ¬(cert246Data.sigField sigEnc s = 0 ∧ cert246Data.sigField sigEnc t = 0) at hzero
        rw [if_neg hzero]
        change 0 < cert246Data.sigCount (cert246Data.sigField sigEnc s) +
          cert246Data.sigCount (cert246Data.sigField sigEnc t) at hcount
        have hactive : cert246Data.nilActive 0
            (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
              cert246Data.sigCount (cert246Data.sigField sigEnc t)) = false := by
          unfold cert246Data.nilActive
          rw [Nat.ble_eq_true_of_le (Nat.zero_le _)]
          simp only [Bool.and'_eq_and, Bool.true_and]
          cases hble : Nat.ble
              (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
                cert246Data.sigCount (cert246Data.sigField sigEnc t)) 0 with
          | false => rfl
          | true =>
              have hle := Nat.le_of_ble_eq_true hble
              omega
        simp only [hactive]
  | succ previous inductionHypothesis =>
      intro hlevel t ht s hst
      have hs : s < S := by omega
      have hlookup : ∀ first < S, ∀ second < S,
          cert246Data.nilLevelPreviousAt sigEnc previous shifts pmasks widths masks trees
              first second =
            nilMoment previous (sigOf sigEnc first) (sigOf sigEnc second) := by
        intro first hfirst second hsecond
        rcases Nat.le_total first second with horder | horder
        · simpa only [cert246Data.nilLevelPreviousAt, Nat.add_eq] using
            inductionHypothesis (by omega) second hsecond first horder
        · simpa only [cert246Data.nilLevelPreviousAt, Nat.add_eq, triIdx_comm, Nat.add_comm,
            nilMoment_comm] using
            inductionHypothesis (by omega) first hfirst second horder
      have hentry :
          cert246Data.nilLevelEntry sigEnc eraseEnc factT (previous + 1)
              shifts pmasks widths masks trees s t =
            nilStep (nilMoment previous) (sigOf sigEnc s) (sigOf sigEnc t) := by
        unfold cert246Data.nilLevelEntry
        rw [nilEntryWith_eq_nilRowValWith]
        exact nilRowValWith_eq_nilStep hS hs ht hrows hpart hfactorial (by
          simpa only [Nat.sub_eq, Nat.add_sub_cancel] using hlookup)
      let count := cert246Data.sigCount (cert246Data.sigField sigEnc s) +
        cert246Data.sigCount (cert246Data.sigField sigEnc t)
      have hchecked := hstep (previous + 1) (by omega) hlevel t ht s hst
      change Bool.rec (motive := fun _ ↦ ℕ) 0
          (cert246Data.nilLevelAt shifts pmasks widths masks trees (previous + 1)
            (cert246Data.triIdx s t))
          (cert246Data.nilActive (previous + 1) count) =
        Bool.rec (motive := fun _ ↦ ℕ) 0
          (cert246Data.nilLevelEntry sigEnc eraseEnc factT (previous + 1)
            shifts pmasks widths masks trees s t)
          (cert246Data.nilActive (previous + 1) count) at hchecked
      rcases hactive : cert246Data.nilActive (previous + 1) count with _ | _
      · change 0 = nilMoment (previous + 1) (sigOf sigEnc s) (sigOf sigEnc t)
        symm
        have hcard : (sigOf sigEnc s).card + (sigOf sigEnc t).card = count := by
          simp only [sigOf_card, count]
        by_cases hlower : previous + 1 ≤ count
        · have hupper : 2 * (previous + 1) < count := by
            by_contra hnot
            have hle : count ≤ 2 * (previous + 1) := by omega
            have htrue : cert246Data.nilActive (previous + 1) count = true := by
              simp [cert246Data.nilActive, hlower, hle]
            rw [htrue] at hactive
            simp at hactive
          exact nilMoment_eq_zero_of_count_gt (previous + 1)
            (sigOf sigEnc s) (sigOf sigEnc t) (by omega)
        · exact nilMoment_eq_zero_of_count_lt (previous + 1)
            (sigOf sigEnc s) (sigOf sigEnc t) (by omega)
      · simp only [hactive] at hchecked
        change cert246Data.nilLevelAt shifts pmasks widths masks trees (previous + 1)
            (cert246Data.triIdx s t) =
          nilMoment (previous + 1) (sigOf sigEnc s) (sigOf sigEnc t)
        exact hchecked.trans (hentry.trans (congrFun
          (congrFun (nilMoment_succ previous) (sigOf sigEnc s)) (sigOf sigEnc t)).symm)

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.ResultSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-! # Soundness of the binomial reconstruction -/


namespace PrimeGaps.Gap246

open Finset

private theorem gatedScan_sound_ResultSound (used : ℕ → Bool) (value : ℕ → ℕ) :
    ∀ count cursor accumulator,
      Nat.rec
        (fun _ accumulator' ↦ accumulator')
        (fun _ inductionHypothesis cursor' accumulator' ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator' (accumulator' + value cursor') (used cursor')))
        count cursor accumulator =
      accumulator + ∑ i ∈ Finset.range count,
        if used (cursor + i) = true then value (cursor + i) else 0
  | 0, _, _ => by simp
  | count + 1, cursor, accumulator => by
      dsimp only
      rw [gatedScan_sound_ResultSound used value count cursor.succ
        (Bool.rec accumulator (accumulator + value cursor) (used cursor)),
        sum_range_head
          (fun i ↦ if used i = true then value i else 0) cursor count]
      rcases used cursor <;> simp
      omega

/-- Above the combined signature cardinality, every term in a binomial moment vanishes. -/
theorem binomialMoment_eq_sum_card (dimension : ℕ) (left right : Multiset ℕ)
    (hcount : left.card + right.card ≤ dimension) :
    binomialMoment dimension left right =
      ∑ level ∈ Finset.range (left.card + right.card + 1),
        dimension.choose level * nilMoment level left right := by
  let count := left.card + right.card
  have hsplit : dimension + 1 = count + 1 + (dimension - count) := by omega
  rw [binomialMoment, hsplit, Finset.sum_range_add]
  have htail :
      (∑ offset ∈ Finset.range (dimension - count),
        dimension.choose (count + 1 + offset) *
          nilMoment (count + 1 + offset) left right) = 0 := by
    refine Finset.sum_eq_zero fun offset _ ↦ ?_
    rw [nilMoment_eq_zero_of_count_lt (count + 1 + offset) left right (by omega),
      Nat.mul_zero]
  rw [htail, Nat.add_zero]

/-- The independent-level reconstruction fold is the corresponding finite gated sum. -/
theorem nilMomentPairLevels_eq_sum
    (outWidth dimension maxLevel sigEnc : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (s t : ℕ) :
    cert246Data.nilMomentPairLevels outWidth dimension maxLevel sigEnc
        shifts pmasks widths masks trees s t =
      let count := cert246Data.sigCount (cert246Data.sigField sigEnc s) +
        cert246Data.sigCount (cert246Data.sigField sigEnc t)
      ∑ level ∈ Finset.range (Nat.min count maxLevel + 1),
        if count ≤ 2 * level then
          cert246Data.nilLevelAt shifts pmasks widths masks trees level
              (cert246Data.triIdx s t) *
            ((dimension - 1).choose level + (dimension.choose level).shiftLeft outWidth)
        else 0 := by
  unfold cert246Data.nilMomentPairLevels
  let count := cert246Data.sigCount (cert246Data.sigField sigEnc s) +
    cert246Data.sigCount (cert246Data.sigField sigEnc t)
  let value : ℕ → ℕ := fun level ↦
    cert246Data.nilLevelAt shifts pmasks widths masks trees level
        (cert246Data.triIdx s t) *
      ((dimension - 1).choose level + (dimension.choose level).shiftLeft outWidth)
  let used : ℕ → Bool := fun level ↦ Nat.ble count (2 * level)
  calc
    Nat.rec
        (fun _ accumulator ↦ accumulator)
        (fun _ inductionHypothesis level accumulator ↦
          inductionHypothesis level.succ
            (Bool.rec accumulator (accumulator + value level) (used level)))
        (Nat.min count maxLevel + 1) 0 0 =
      ∑ level ∈ Finset.range (Nat.min count maxLevel + 1),
        if used level = true then value level else 0 := by
      simpa only [Nat.zero_add] using
        gatedScan_sound_ResultSound used value (Nat.min count maxLevel + 1) 0 0
    _ = ∑ level ∈ Finset.range (Nat.min count maxLevel + 1),
        if count ≤ 2 * level then value level else 0 :=
      Finset.sum_congr rfl fun level _ ↦ by simp only [used, Nat.ble_eq]
    _ = _ := rfl

/-- A sound independently packed ladder reconstructs both requested ordinary moments. -/
theorem nilMomentPairLevels_sound
    {outWidth dimension maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ}
    {trees : Lean.RArray (Lean.RArray ℕ)} {s t : ℕ}
    (hcount : cert246Data.sigCount (cert246Data.sigField sigEnc s) +
        cert246Data.sigCount (cert246Data.sigField sigEnc t) =
      (sigOf sigEnc s).card + (sigOf sigEnc t).card)
    (hmax : (sigOf sigEnc s).card + (sigOf sigEnc t).card ≤ maxLevel)
    (hdimension : (sigOf sigEnc s).card + (sigOf sigEnc t).card ≤ dimension - 1)
    (hlookup : ∀ level ≤ (sigOf sigEnc s).card + (sigOf sigEnc t).card,
      Bool.rec (motive := fun _ ↦ ℕ) 0
        (cert246Data.nilLevelAt shifts pmasks widths masks trees level
          (cert246Data.triIdx s t))
        (cert246Data.nilActive level
          (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
            cert246Data.sigCount (cert246Data.sigField sigEnc t))) =
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t))
    (hzeroS : (0 : ℕ) ∉ sigOf sigEnc s) (hzeroT : (0 : ℕ) ∉ sigOf sigEnc t) :
    cert246Data.nilMomentPairLevels outWidth dimension maxLevel sigEnc
        shifts pmasks widths masks trees s t =
      facMomentNat (dimension - 1) (sigOf sigEnc s) (sigOf sigEnc t) +
        (facMomentNat dimension (sigOf sigEnc s) (sigOf sigEnc t)).shiftLeft outWidth := by
  let count := (sigOf sigEnc s).card + (sigOf sigEnc t).card
  rw [nilMomentPairLevels_eq_sum, hcount]
  dsimp only
  rw [Nat.min_eq_min, Nat.min_eq_left hmax]
  have hterms :
      (∑ level ∈ Finset.range (count + 1),
        if count ≤ 2 * level then
          cert246Data.nilLevelAt shifts pmasks widths masks trees level
              (cert246Data.triIdx s t) *
            ((dimension - 1).choose level + (dimension.choose level).shiftLeft outWidth)
        else 0) =
      ∑ level ∈ Finset.range (count + 1),
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t) *
          ((dimension - 1).choose level + (dimension.choose level).shiftLeft outWidth) := by
    refine Finset.sum_congr rfl fun level hlevel ↦ ?_
    have hlevelCount : level ≤ count := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlevel)
    split_ifs with hactive
    · have hsupport : cert246Data.nilActive level
          (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
            cert246Data.sigCount (cert246Data.sigField sigEnc t)) = true := by
        unfold cert246Data.nilActive
        rw [Nat.ble_eq_true_of_le (by rw [hcount]; exact hlevelCount),
          Nat.ble_eq_true_of_le (by rw [hcount]; exact hactive)]
        rfl
      have hvalue := hlookup level hlevelCount
      rw [hsupport] at hvalue
      change cert246Data.nilLevelAt shifts pmasks widths masks trees level
          (cert246Data.triIdx s t) =
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t) at hvalue
      rw [hvalue]
    · rw [nilMoment_eq_zero_of_count_gt level (sigOf sigEnc s) (sigOf sigEnc t)
        (by simpa only [count] using Nat.lt_of_not_ge hactive), Nat.zero_mul]
  rw [hterms]
  have hsplit :
      (∑ level ∈ Finset.range (count + 1),
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t) *
          ((dimension - 1).choose level + (dimension.choose level).shiftLeft outWidth)) =
      (∑ level ∈ Finset.range (count + 1),
        (dimension - 1).choose level * nilMoment level (sigOf sigEnc s) (sigOf sigEnc t)) +
      (∑ level ∈ Finset.range (count + 1),
        dimension.choose level * nilMoment level (sigOf sigEnc s) (sigOf sigEnc t)
          ).shiftLeft outWidth :=
    calc
      _ = ∑ level ∈ Finset.range (count + 1),
          ((dimension - 1).choose level * nilMoment level (sigOf sigEnc s) (sigOf sigEnc t) +
            (dimension.choose level *
              nilMoment level (sigOf sigEnc s) (sigOf sigEnc t)).shiftLeft outWidth) := by
        refine Finset.sum_congr rfl fun level _ ↦ ?_
        simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Finset.sum_mul]
  rw [hsplit, ← binomialMoment_eq_sum_card (dimension - 1) _ _ hdimension,
    ← binomialMoment_eq_sum_card dimension _ _ (by omega),
    ← facMomentNat_eq_binomialMoment hzeroS hzeroT (dimension - 1),
    ← facMomentNat_eq_binomialMoment hzeroS hzeroT dimension]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.BoundSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-! # Soundness of predecessor-moment bound checks -/


namespace PrimeGaps.Gap246

private theorem gatedScan_sound_BoundSound (used : ℕ → Bool) (value : ℕ → ℕ) :
    ∀ count cursor accumulator,
      Nat.rec
        (fun _ accumulator' ↦ accumulator')
        (fun _ inductionHypothesis cursor' accumulator' ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator' (accumulator' + value cursor') (used cursor')))
        count cursor accumulator =
      accumulator + ∑ i ∈ Finset.range count,
        if used (cursor + i) = true then value (cursor + i) else 0
  | 0, _, _ => by simp
  | count + 1, cursor, accumulator => by
      dsimp only
      rw [gatedScan_sound_BoundSound used value count cursor.succ
        (Bool.rec accumulator (accumulator + value cursor) (used cursor)),
        sum_range_head (fun i ↦ if used i = true then value i else 0) cursor count]
      cases used cursor <;> simp
      omega

private theorem gatedScan_congr (used : ℕ → Bool) (value₁ value₂ : ℕ → ℕ) :
    ∀ count cursor accumulator, (∀ i < count, value₁ (cursor + i) = value₂ (cursor + i)) →
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator' ↦ accumulator')
        (fun _ inductionHypothesis cursor' accumulator' ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator' (Nat.add accumulator' (value₁ cursor')) (used cursor')))
        count cursor accumulator =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator' ↦ accumulator')
        (fun _ inductionHypothesis cursor' accumulator' ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator' (Nat.add accumulator' (value₂ cursor')) (used cursor')))
        count cursor accumulator := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count inductionHypothesis =>
      intro cursor accumulator hvalues
      dsimp only
      rw [show value₁ cursor = value₂ cursor by simpa using hvalues 0 (Nat.succ_pos count)]
      refine inductionHypothesis cursor.succ _ fun i hi ↦ ?_
      have hshift := hvalues (i + 1) (by omega)
      rwa [(by omega : cursor + (i + 1) = cursor.succ + i)] at hshift

/-- The split-level single-dimension reconstruction is a finite gated sum. -/
theorem nilMomentValueLevels_eq_sum (dimension maxLevel sigEnc : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ) (trees : Lean.RArray (Lean.RArray ℕ)) (s t : ℕ) :
    cert246Data.nilMomentValueLevels dimension maxLevel sigEnc
        shifts pmasks widths masks trees s t =
      let count := cert246Data.sigCount (cert246Data.sigField sigEnc s) +
        cert246Data.sigCount (cert246Data.sigField sigEnc t)
      ∑ level ∈ Finset.range (Nat.min count maxLevel + 1),
        if count ≤ 2 * level then
          cert246Data.nilLevelAt shifts pmasks widths masks trees level
              (cert246Data.triIdx s t) * dimension.choose level
        else 0 := by
  unfold cert246Data.nilMomentValueLevels
  let count := Nat.add
    (cert246Data.sigCount (cert246Data.sigField sigEnc s))
    (cert246Data.sigCount (cert246Data.sigField sigEnc t))
  let value : ℕ → ℕ := fun level ↦
    cert246Data.nilLevelAt shifts pmasks widths masks trees level
        (cert246Data.triIdx s t) * dimension.choose level
  let used : ℕ → Bool := fun level ↦ Nat.ble count (2 * level)
  calc
    Nat.rec
        (fun _ accumulator ↦ accumulator)
        (fun _ inductionHypothesis level accumulator ↦
          inductionHypothesis level.succ
            (Bool.rec accumulator (accumulator + value level) (used level)))
        (Nat.min count maxLevel + 1) 0 0 =
      ∑ level ∈ Finset.range (Nat.min count maxLevel + 1),
        if used level = true then value level else 0 := by
      simpa only [Nat.zero_add] using
        gatedScan_sound_BoundSound used value (Nat.min count maxLevel + 1) 0 0
    _ = ∑ level ∈ Finset.range (Nat.min count maxLevel + 1),
        if count ≤ 2 * level then value level else 0 :=
      Finset.sum_congr rfl fun level _ ↦ by simp only [used, Nat.ble_eq]
    _ = _ := rfl

/-- A sound independently packed ladder reconstructs one factorial moment. -/
theorem nilMomentValueLevels_sound
    {dimension maxLevel sigEnc : ℕ} {shifts pmasks widths masks : Lean.RArray ℕ}
    {trees : Lean.RArray (Lean.RArray ℕ)} {s t : ℕ}
    (hcount : cert246Data.sigCount (cert246Data.sigField sigEnc s) +
        cert246Data.sigCount (cert246Data.sigField sigEnc t) =
      (sigOf sigEnc s).card + (sigOf sigEnc t).card)
    (hmax : (sigOf sigEnc s).card + (sigOf sigEnc t).card ≤ maxLevel)
    (hdimension : (sigOf sigEnc s).card + (sigOf sigEnc t).card ≤ dimension)
    (hlookup : ∀ level ≤ (sigOf sigEnc s).card + (sigOf sigEnc t).card,
      Bool.rec (motive := fun _ ↦ Nat) 0
        (cert246Data.nilLevelAt shifts pmasks widths masks trees level
          (cert246Data.triIdx s t))
        (cert246Data.nilActive level
          (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
            cert246Data.sigCount (cert246Data.sigField sigEnc t))) =
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t))
    (hzeroS : (0 : ℕ) ∉ sigOf sigEnc s) (hzeroT : (0 : ℕ) ∉ sigOf sigEnc t) :
    cert246Data.nilMomentValueLevels dimension maxLevel sigEnc
        shifts pmasks widths masks trees s t =
      facMomentNat dimension (sigOf sigEnc s) (sigOf sigEnc t) := by
  let count := (sigOf sigEnc s).card + (sigOf sigEnc t).card
  rw [nilMomentValueLevels_eq_sum, hcount]
  dsimp only
  rw [Nat.min_eq_min, Nat.min_eq_left hmax]
  have hterms :
      (∑ level ∈ Finset.range (count + 1),
        if count ≤ 2 * level then
          cert246Data.nilLevelAt shifts pmasks widths masks trees level
              (cert246Data.triIdx s t) * dimension.choose level
        else 0) =
      ∑ level ∈ Finset.range (count + 1),
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t) * dimension.choose level := by
    refine Finset.sum_congr rfl fun level hlevel ↦ ?_
    have hlevelCount : level ≤ count := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlevel)
    split_ifs with hactive
    · have hsupport : cert246Data.nilActive level
          (cert246Data.sigCount (cert246Data.sigField sigEnc s) +
            cert246Data.sigCount (cert246Data.sigField sigEnc t)) = true := by
        unfold cert246Data.nilActive
        rw [Nat.ble_eq_true_of_le (by rw [hcount]; exact hlevelCount),
          Nat.ble_eq_true_of_le (by rw [hcount]; exact hactive)]
        rfl
      have hvalue := hlookup level hlevelCount
      rw [hsupport] at hvalue
      change cert246Data.nilLevelAt shifts pmasks widths masks trees level
          (cert246Data.triIdx s t) =
        nilMoment level (sigOf sigEnc s) (sigOf sigEnc t) at hvalue
      rw [hvalue]
    · rw [nilMoment_eq_zero_of_count_gt level (sigOf sigEnc s) (sigOf sigEnc t)
          (by simpa only [count] using Nat.lt_of_not_ge hactive), Nat.zero_mul]
  rw [hterms, facMomentNat_eq_binomialMoment hzeroS hzeroT dimension,
    binomialMoment_eq_sum_card dimension _ _ hdimension]
  exact Finset.sum_congr rfl fun level _ ↦ Nat.mul_comm _ _

private theorem levelScan_sound (check : ℕ → Bool) :
    ∀ fuel cursor,
      Nat.rec (motive := fun _ ↦ ℕ → Bool)
        (fun _ ↦ true)
        (fun _ inductionHypothesis level ↦
          Bool.rec false (inductionHypothesis (Nat.succ level)) (check level))
        fuel cursor = true →
      ∀ level, cursor ≤ level → level < cursor + fuel → check level = true := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ level _ hupper ↦ absurd hupper (by omega)
  | succ fuel inductionHypothesis =>
      intro cursor hscan level hlower hupper
      dsimp only at hscan
      rcases hcheck : check cursor with _ | _
      · simp [hcheck] at hscan
      · rcases Nat.eq_or_lt_of_le hlower with rfl | hlower'
        · exact hcheck
        · rw [hcheck] at hscan
          exact inductionHypothesis cursor.succ hscan level hlower' (by omega)

/-- The primitive reference builder of the coefficient check computes `Nat.choose`. -/
theorem binomial_eq_choose (dimension level : ℕ) :
    cert246Data.binomial dimension level = Nat.choose dimension level := by
  induction level with
  | zero => exact (Nat.choose_zero_right dimension).symm
  | succ level inductionHypothesis =>
      change cert246Data.binomial dimension level * (dimension - level) / (level + 1) = _
      rw [inductionHypothesis, ← Nat.choose_succ_right_eq,
        Nat.mul_div_cancel _ (Nat.succ_pos level)]

/-- Every level of a checked coefficient table holds both binomial coefficients. -/
theorem coeffCheck_sound {dimension maxLevel coeffT : ℕ}
    (h : cert246Data.coeffCheck dimension maxLevel coeffT = true) (level : ℕ)
    (hlevel : level ≤ maxLevel) :
    Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
          340282366920938463463374607431768211455) 18446744073709551615 =
        Nat.choose (Nat.sub dimension 1) level ∧
      Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455) 64 = Nat.choose dimension level := by
  simpa only [Bool.and_eq_true, Nat.beq_eq, binomial_eq_choose] using levelScan_sound
    (fun level ↦ Bool.and
      (Nat.beq (Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455) 18446744073709551615)
        (cert246Data.binomial (Nat.sub dimension 1) level))
      (Nat.beq (Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455) 64)
        (cert246Data.binomial dimension level)))
    (Nat.succ maxLevel) 0 h level (Nat.zero_le level) (by omega)

private theorem bleBranch_eq_min (count maxLevel : ℕ) :
    Bool.rec (motive := fun _ ↦ ℕ) maxLevel count (Nat.ble count maxLevel) =
      Nat.min count maxLevel := by
  rcases hble : Nat.ble count maxLevel with _ | _
  · have hgt : ¬count ≤ maxLevel := by
      simpa only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] using hble
    rw [Nat.min_eq_min, min_eq_right (by omega : maxLevel ≤ count)]
  · rw [Nat.min_eq_min, min_eq_left (Nat.le_of_ble_eq_true hble)]

private theorem pairedRec_fst (used : ℕ → Bool) (first second : ℕ → ℕ) :
    ∀ count cursor firstAccumulator secondAccumulator,
      (Nat.rec (motive := fun _ ↦ ℕ → ℕ × ℕ → ℕ × ℕ)
        (fun _ state ↦ state)
        (fun _ inductionHypothesis cursor' state ↦
          inductionHypothesis cursor'.succ
            (Bool.rec state
              (Nat.add state.1 (first cursor'), Nat.add state.2 (second cursor'))
              (used cursor')))
        count cursor (firstAccumulator, secondAccumulator)).1 =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator ↦ accumulator)
        (fun _ inductionHypothesis cursor' accumulator ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator (Nat.add accumulator (first cursor')) (used cursor')))
        count cursor firstAccumulator := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count inductionHypothesis =>
      intro cursor firstAccumulator secondAccumulator
      dsimp only
      cases used cursor <;> exact inductionHypothesis _ _ _

private theorem pairedRec_snd (used : ℕ → Bool) (first second : ℕ → ℕ) :
    ∀ count cursor firstAccumulator secondAccumulator,
      (Nat.rec (motive := fun _ ↦ ℕ → ℕ × ℕ → ℕ × ℕ)
        (fun _ state ↦ state)
        (fun _ inductionHypothesis cursor' state ↦
          inductionHypothesis cursor'.succ
            (Bool.rec state
              (Nat.add state.1 (first cursor'), Nat.add state.2 (second cursor'))
              (used cursor')))
        count cursor (firstAccumulator, secondAccumulator)).2 =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator ↦ accumulator)
        (fun _ inductionHypothesis cursor' accumulator ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator (Nat.add accumulator (second cursor')) (used cursor')))
        count cursor secondAccumulator := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count inductionHypothesis =>
      intro cursor firstAccumulator secondAccumulator
      dsimp only
      cases used cursor <;> exact inductionHypothesis _ _ _

/-- The split-level fused reconstruction has the same packed component as its pair fold. -/
theorem nilMomentPairPredLevels_fst {outWidth dimension coeffT maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ} {trees : Lean.RArray (Lean.RArray ℕ)} {s t : ℕ}
    (hcoeff : cert246Data.coeffCheck dimension maxLevel coeffT = true) :
    (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
      shifts pmasks widths masks trees s t).1 =
      cert246Data.nilMomentPairLevels outWidth dimension maxLevel sigEnc
        shifts pmasks widths masks trees s t := by
  unfold cert246Data.nilMomentPairPredLevels cert246Data.nilMomentPairLevels
  let count := Nat.add
    (cert246Data.sigCount (cert246Data.sigField sigEnc s))
    (cert246Data.sigCount (cert246Data.sigField sigEnc t))
  let entry : ℕ → ℕ := fun level ↦
    cert246Data.nilLevelAt shifts pmasks widths masks trees level (cert246Data.triIdx s t)
  let low : ℕ → ℕ := fun level ↦
    Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 18446744073709551615
  let high : ℕ → ℕ := fun level ↦
    Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 64
  let tableFirst : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.add (low level) (Nat.shiftLeft (high level) outWidth))
  let chooseFirst : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.add (Nat.choose (Nat.sub dimension 1) level)
      (Nat.shiftLeft (Nat.choose dimension level) outWidth))
  let second : ℕ → ℕ := fun level ↦ Nat.mul (entry level) (low level)
  let used : ℕ → Bool := fun level ↦ Nat.ble count (Nat.mul 2 level)
  have hlevels : ∀ i < Nat.min count maxLevel + 1,
      tableFirst (0 + i) = chooseFirst (0 + i) := by
    intro i hi
    obtain ⟨hlow, hhigh⟩ := coeffCheck_sound hcoeff i
      (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.min_le_right count maxLevel))
    simp only [tableFirst, chooseFirst, low, high, Nat.zero_add, hlow, hhigh]
  simpa only [count, entry, low, high, tableFirst, chooseFirst, second, used,
      bleBranch_eq_min] using
    (pairedRec_fst used tableFirst second (Nat.min count maxLevel + 1) 0 0 0).trans
      (gatedScan_congr used tableFirst chooseFirst (Nat.min count maxLevel + 1) 0 0 hlevels)

/-- The split-level fused reconstruction's second component is its predecessor fold. -/
theorem nilMomentPairPredLevels_snd {outWidth dimension coeffT maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ} {trees : Lean.RArray (Lean.RArray ℕ)} {s t : ℕ}
    (hcoeff : cert246Data.coeffCheck dimension maxLevel coeffT = true) :
    (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
      shifts pmasks widths masks trees s t).2 =
      cert246Data.nilMomentValueLevels (Nat.sub dimension 1) maxLevel sigEnc
        shifts pmasks widths masks trees s t := by
  unfold cert246Data.nilMomentPairPredLevels cert246Data.nilMomentValueLevels
  let count := Nat.add
    (cert246Data.sigCount (cert246Data.sigField sigEnc s))
    (cert246Data.sigCount (cert246Data.sigField sigEnc t))
  let entry : ℕ → ℕ := fun level ↦
    cert246Data.nilLevelAt shifts pmasks widths masks trees level (cert246Data.triIdx s t)
  let low : ℕ → ℕ := fun level ↦
    Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 18446744073709551615
  let high : ℕ → ℕ := fun level ↦
    Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 64
  let first : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.add (low level) (Nat.shiftLeft (high level) outWidth))
  let tableSecond : ℕ → ℕ := fun level ↦ Nat.mul (entry level) (low level)
  let chooseSecond : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.choose (Nat.sub dimension 1) level)
  let used : ℕ → Bool := fun level ↦ Nat.ble count (Nat.mul 2 level)
  have hlevels : ∀ i < Nat.min count maxLevel + 1,
      tableSecond (0 + i) = chooseSecond (0 + i) := by
    intro i hi
    simp only [tableSecond, chooseSecond, low, Nat.zero_add, (coeffCheck_sound hcoeff i
      (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.min_le_right count maxLevel))).1]
  simpa only [count, entry, low, high, first, tableSecond, chooseSecond, used,
      bleBranch_eq_min] using
    (pairedRec_snd used first tableSecond (Nat.min count maxLevel + 1) 0 0 0).trans
      (gatedScan_congr used tableSecond chooseSecond (Nat.min count maxLevel + 1) 0 0 hlevels)

private theorem resultWindowCons {P : ℕ → ℕ → Prop} {C : ℕ → Prop}
    {s index count : ℕ} (head : P s index)
    (tail : ∀ j < count, P (s + 1 + j) (index + 1 + j))
    (continuation : C (index + 1 + count)) :
    (∀ j < count + 1, P (s + j) (index + j)) ∧ C (index + (count + 1)) := by
  refine ⟨fun j hj ↦ ?_, by rwa [(by omega : index + (count + 1) = index + 1 + count)]⟩
  rcases j with _ | j
  · simpa using head
  · simpa [(by omega : s + (j + 1) = s + 1 + j),
      (by omega : index + (j + 1) = index + 1 + j)] using tail j (by omega)

private theorem resultScan_sound (check : ℕ → ℕ → ℕ → Bool) (next : ℕ → ℕ → ℕ)
    (cursor : ℕ → ℕ) (hnext : ∀ index, next index (cursor index) = cursor (index + 1))
    (continuation : ℕ → ℕ → Bool) : ∀ count s index : ℕ,
      Nat.rec
        (fun _ index' current ↦ continuation index' current)
        (fun _ inductionHypothesis s' index' current ↦
          Bool.rec false
            (inductionHypothesis s'.succ index'.succ (next index' current))
            (check s' index' current))
        count s index (cursor index) = true →
      (∀ j < count, check (s + j) (index + j) (cursor (index + j)) = true) ∧
        continuation (index + count) (cursor (index + count)) = true
  | 0, _, _, h => ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), h⟩
  | count + 1, s, index, h => by
      dsimp only at h
      rw [hnext index] at h
      rcases hcheck : check s index (cursor index) with _ | _
      · simp [hcheck] at h
      · rw [hcheck] at h
        obtain ⟨hall, hcontinuation⟩ :=
          resultScan_sound check next cursor hnext continuation count s.succ index.succ h
        exact resultWindowCons (P := fun a b ↦ check a b (cursor b) = true)
          (C := fun b ↦ continuation b (cursor b) = true) hcheck hall hcontinuation

private noncomputable def resultRow (cs pmask width : ℕ) (tree : Lean.RArray ℕ)
    (check : ℕ → ℕ → ℕ → Bool) (continuation : ℕ → ℕ → ℕ → Bool) (t index current : ℕ) : Bool :=
  Nat.rec
    (fun _ index' current' ↦ continuation t.succ index' current')
    (fun _ inductionHypothesis s index' current' ↦
      Bool.rec false
        (inductionHypothesis s.succ index'.succ
          (Bool.rec (current'.shiftRight width)
            (tree.get (index'.succ.shiftRight cs)) ((index'.land pmask).beq pmask)))
        (check s t current'))
    t.succ 0 index current

private noncomputable def resultRows (cs pmask width : ℕ) (tree : Lean.RArray ℕ)
    (check : ℕ → ℕ → ℕ → Bool) (count t index current : ℕ) : Bool :=
  Nat.rec
    (fun _ _ _ ↦ true)
    (fun _ inductionHypothesis t' index' current' ↦
      resultRow cs pmask width tree check inductionHypothesis t' index' current')
    count t index current

private theorem resultRow_sound {cs pmask width : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (check : ℕ → ℕ → ℕ → Bool)
    (continuation : ℕ → ℕ → ℕ → Bool) (t index : ℕ)
    (h : resultRow cs pmask width tree check continuation t index
      (cursorAt cs pmask width tree index) = true) :
    (∀ s ≤ t, check s t (cursorAt cs pmask width tree (index + s)) = true) ∧
      continuation (t + 1) (index + (t + 1))
        (cursorAt cs pmask width tree (index + (t + 1))) = true := by
  unfold resultRow at h
  obtain ⟨hall, hcontinuation⟩ := resultScan_sound _ _
    (cursorAt cs pmask width tree) (cursorAt_next hpmask) _ t.succ 0 index h
  refine ⟨fun s hs ↦ ?_, hcontinuation⟩
  simpa only [Nat.zero_add] using hall s (Nat.lt_succ_of_le hs)

private theorem resultRowsBase_shift (index t j s : ℕ) :
    index + (t + 1) + rowsBase (t + 1) j + s = index + rowsBase t (j + 1) + s := by
  rw [rowsBase_succ]
  omega

private theorem resultRows_sound {cs pmask width : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (check : ℕ → ℕ → ℕ → Bool) :
    ∀ count t index,
      resultRows cs pmask width tree check count t index
          (cursorAt cs pmask width tree index) = true →
        ∀ j < count, ∀ s ≤ t + j,
          check s (t + j) (cursorAt cs pmask width tree (index + rowsBase t j + s)) = true
  | 0, _, _, _ => fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | count + 1, t, index, h => by
      intro j hj s hs
      unfold resultRows at h
      obtain ⟨hentry, hrest⟩ := resultRow_sound hpmask check _ t index h
      rcases j with _ | j
      · simpa [rowsBase] using hentry s (by omega)
      · have result := resultRows_sound hpmask check count t.succ (index + t.succ) hrest
          j (Nat.lt_of_succ_lt_succ hj) s (by omega)
        rwa [resultRowsBase_shift, (by omega : t.succ + j = t + (j + 1))] at result

/-- A successful split-level result block certifies its pair and predecessor bound. -/
theorem nilResultBoundLevelsCheck_sound
    {outWidth pairCs pairPmask pairWidth pairMask coeffT maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ} {trees : Lean.RArray (Lean.RArray ℕ)}
    {resultTree : Lean.RArray ℕ} {tLo tHi index : ℕ}
    (hpairPmask : pairPmask + 1 = 2 ^ pairCs) (hindex : index = rowsBase 0 tLo)
    (h : cert246Data.nilResultBoundLevelsCheck outWidth pairCs pairPmask pairWidth
      pairMask coeffT maxLevel sigEnc shifts pmasks widths masks trees resultTree
      tLo tHi index = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      cert246Data.treeAt pairCs pairPmask pairWidth pairMask resultTree
          (cert246Data.triIdx s t) =
          (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
            shifts pmasks widths masks trees s t).1 ∧
        (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
            shifts pmasks widths masks trees s t).2 < 2 ^ outWidth := by
  let check : ℕ → ℕ → ℕ → Bool := fun s t current ↦
    let reconstructed := cert246Data.nilMomentPairPredLevels outWidth coeffT
      maxLevel sigEnc shifts pmasks widths masks trees s t
    Bool.and' (Nat.beq (Nat.land current pairMask) reconstructed.1)
      (Nat.blt reconstructed.2 (Nat.shiftLeft 1 outWidth))
  change resultRows pairCs pairPmask pairWidth resultTree check (tHi - tLo) tLo index
    (cursorAt pairCs pairPmask pairWidth resultTree index) = true at h
  intro t hlow hhigh s hst
  have hentry := resultRows_sound hpairPmask check (tHi - tLo) tLo index h
    (t - tLo) (by omega) s (by omega)
  have ht : tLo + (t - tLo) = t := by omega
  have htableIndex : index + rowsBase tLo (t - tLo) + s = cert246Data.triIdx s t := by
    rw [hindex, triIdx_eq hst, ← rowsBase_add, ht]
  rw [ht, htableIndex] at hentry
  simp only [check, Bool.and'_eq_and, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hentry
  rw [← treeAt_cursorAt] at hentry
  refine ⟨hentry.1, ?_⟩
  simpa only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul] using hentry.2

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Moments.LevelConcreteSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Concrete soundness of the independently packed packed moment levels -/


namespace PrimeGaps.Gap246

/-- Every concrete decoded signature is zero-free. -/
theorem levelCertZeroFree : ∀ row < 272, (0 : ℕ) ∉ sigOf cert246Data.sigEnc row :=
  fun row hrow ↦ zero_notMem_decodeSig fun position hposition ↦
    (certRows row hrow).nib_pos position hposition

/-- A concrete pair of signatures contains at most twenty-four parts. -/
theorem levelCertPairCount (s t : ℕ) (hs : s < 272) (ht : t < 272) :
    (sigOf cert246Data.sigEnc s).card + (sigOf cert246Data.sigEnc t).card ≤ 24 := by
  rw [sigOf_card, sigOf_card]
  have hsCount := (certRows s hs).count_le
  have htCount := (certRows t ht).count_le
  omega

/-- The concrete support-masked transition equations. -/
abbrev ConcreteLevelSteps : Prop :=
  ∀ level, 0 < level → level ≤ 24 → ∀ t < 272, ∀ s ≤ t,
    let active := cert246Data.nilActive level
      (cert246Data.sigCount (cert246Data.sigField cert246Data.sigEnc s) +
        cert246Data.sigCount (cert246Data.sigField cert246Data.sigEnc t))
    Bool.rec (motive := fun _ ↦ ℕ) 0
      (cert246Data.nilLevelAt cert246Data.nilLevelShifts
        cert246Data.nilLevelPmasks cert246Data.nilLevelWidths cert246Data.nilLevelMasks
        cert246Data.nilLevelTrees level (cert246Data.triIdx s t)) active =
      Bool.rec (motive := fun _ ↦ ℕ) 0
        (cert246Data.nilLevelEntry cert246Data.sigEnc cert246Data.eraseEnc
        cert246Data.factT level cert246Data.nilLevelShifts cert246Data.nilLevelPmasks
        cert246Data.nilLevelWidths cert246Data.nilLevelMasks cert246Data.nilLevelTrees s t)
        active

/-- The concrete support-masked nilpotent ladder. -/
abbrev ConcreteLevelLadder : Prop :=
  ∀ level ≤ 24, ∀ t < 272, ∀ s ≤ t,
    Bool.rec (motive := fun _ ↦ ℕ) 0
      (cert246Data.nilLevelAt cert246Data.nilLevelShifts
        cert246Data.nilLevelPmasks cert246Data.nilLevelWidths cert246Data.nilLevelMasks
        cert246Data.nilLevelTrees level (cert246Data.triIdx s t))
      (cert246Data.nilActive level
        (cert246Data.sigCount (cert246Data.sigField cert246Data.sigEnc s) +
          cert246Data.sigCount (cert246Data.sigField cert246Data.sigEnc t))) =
      nilMoment level (sigOf cert246Data.sigEnc s) (sigOf cert246Data.sigEnc t)

/-- Checked independent levels identify the complete concrete nilpotent ladder. -/
theorem concreteNilLevelLadderSound
    (hbase : ∀ t < 272, ∀ s ≤ t,
      cert246Data.nilLevelAt cert246Data.nilLevelShifts cert246Data.nilLevelPmasks
          cert246Data.nilLevelWidths cert246Data.nilLevelMasks cert246Data.nilLevelTrees
          0 (cert246Data.triIdx s t) =
        if cert246Data.sigField cert246Data.sigEnc s = 0 ∧
            cert246Data.sigField cert246Data.sigEnc t = 0 then 1 else 0)
    (hstep : ConcreteLevelSteps) : ConcreteLevelLadder :=
  nilLevelLadder_sound (S := 272) (maxNib := 12) (partBound := 12)
    (sigEnc := cert246Data.sigEnc) (eraseEnc := cert246Data.eraseEnc)
    (factT := cert246Data.factT) (lastLevel := 24)
    (shifts := cert246Data.nilLevelShifts) (pmasks := cert246Data.nilLevelPmasks)
    (widths := cert246Data.nilLevelWidths) (masks := cert246Data.nilLevelMasks)
    (trees := cert246Data.nilLevelTrees) (by norm_num) certRows certEncoding certParts
    (fun n hn ↦ certFactorials n (by omega)) hbase hstep

/-- The gathered split-level checks imply both factorial moments in every final pair. -/
theorem concreteMomentLevelPairsSound
    (hbase : ∀ t < 272, ∀ s ≤ t,
      cert246Data.nilLevelAt cert246Data.nilLevelShifts cert246Data.nilLevelPmasks
          cert246Data.nilLevelWidths cert246Data.nilLevelMasks cert246Data.nilLevelTrees
          0 (cert246Data.triIdx s t) =
        if cert246Data.sigField cert246Data.sigEnc s = 0 ∧
            cert246Data.sigField cert246Data.sigEnc t = 0 then 1 else 0)
    (hstep : ConcreteLevelSteps)
    (hresult : ∀ t < 272, ∀ s ≤ t,
      cert246Data.treeAt 7 127 512 (2 ^ 512 - 1) cert246Data.pairT
          (cert246Data.triIdx s t) =
        cert246Data.nilMomentPairLevels 256 50 24 cert246Data.sigEnc
          cert246Data.nilLevelShifts cert246Data.nilLevelPmasks
          cert246Data.nilLevelWidths cert246Data.nilLevelMasks
          cert246Data.nilLevelTrees s t) :
    ∀ t < 272, ∀ s ≤ t,
      cert246Data.treeAt 7 127 512 (2 ^ 512 - 1) cert246Data.pairT
          (cert246Data.triIdx s t) =
        facMomentNat 49 (sigOf cert246Data.sigEnc s) (sigOf cert246Data.sigEnc t) +
          (facMomentNat 50 (sigOf cert246Data.sigEnc s)
            (sigOf cert246Data.sigEnc t)).shiftLeft 256 := by
  have hladder := concreteNilLevelLadderSound hbase hstep
  intro t ht s hst
  have hpair := levelCertPairCount s t (by omega) ht
  rw [hresult t ht s hst]
  exact nilMomentPairLevels_sound (by simp only [sigOf_card]) hpair (by omega)
    (fun level hlevel ↦ hladder level (hlevel.trans hpair) t ht s hst)
    (levelCertZeroFree s (by omega)) (levelCertZeroFree t ht)

/-- A checked split-level predecessor bound implies the mathematical moment bound. -/
theorem concreteMomentPredLevelBoundSound
    (hbase : ∀ t < 272, ∀ s ≤ t,
      cert246Data.nilLevelAt cert246Data.nilLevelShifts cert246Data.nilLevelPmasks
          cert246Data.nilLevelWidths cert246Data.nilLevelMasks cert246Data.nilLevelTrees
          0 (cert246Data.triIdx s t) =
        if cert246Data.sigField cert246Data.sigEnc s = 0 ∧
            cert246Data.sigField cert246Data.sigEnc t = 0 then 1 else 0)
    (hstep : ConcreteLevelSteps)
    (hbound : ∀ t < 272, ∀ s ≤ t,
      cert246Data.nilMomentValueLevels 49 24 cert246Data.sigEnc
        cert246Data.nilLevelShifts cert246Data.nilLevelPmasks
        cert246Data.nilLevelWidths cert246Data.nilLevelMasks
        cert246Data.nilLevelTrees s t < 2 ^ 256) :
    ∀ t < 272, ∀ s ≤ t,
      facMomentNat 49 (sigOf cert246Data.sigEnc s) (sigOf cert246Data.sigEnc t) <
        2 ^ 256 := by
  have hladder := concreteNilLevelLadderSound hbase hstep
  intro t ht s hst
  have hpair := levelCertPairCount s t (by omega) ht
  calc
    facMomentNat 49 (sigOf cert246Data.sigEnc s) (sigOf cert246Data.sigEnc t) =
        cert246Data.nilMomentValueLevels 49 24 cert246Data.sigEnc
          cert246Data.nilLevelShifts cert246Data.nilLevelPmasks
          cert246Data.nilLevelWidths cert246Data.nilLevelMasks
          cert246Data.nilLevelTrees s t :=
      (nilMomentValueLevels_sound (by simp only [sigOf_card]) hpair (by omega)
        (fun level hlevel ↦ hladder level (hlevel.trans hpair) t ht s hst)
        (levelCertZeroFree s (by omega)) (levelCertZeroFree t ht)).symm
    _ < 2 ^ 256 := hbound t ht s hst

end PrimeGaps.Gap246
end

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open PrimeGaps PrimeGaps.Gap246 cert246Data
private theorem factorial_pair_lower (s t : ℕ) (ht : t < 272) (hs : s ≤ t) :
    treeAt 7 127 512 (2 ^ 512 - 1) pairT (triIdx s t) =
       facMomentNat 49 (sigOf sigEnc s) (sigOf sigEnc t) +
       (facMomentNat 50 (sigOf sigEnc s) (sigOf sigEnc t)).shiftLeft 256 ∧
    facMomentNat 49 (sigOf sigEnc s) (sigOf sigEnc t) < 2 ^ 256 := by
  have hb : ∀ t < 272, ∀ s ≤ t,
      nilLevelAt nilLevelShifts nilLevelPmasks nilLevelWidths nilLevelMasks nilLevelTrees 0
        (triIdx s t) = if sigField sigEnc s = 0 ∧ sigField sigEnc t = 0 then 1 else 0 :=
    fun t ht s hs => moment_base_values s t ht hs
  have hstep : ConcreteLevelSteps := by
    intro j hpos hj t ht s hs
    dsimp only
    cases ha : nilActive j (sigCount (sigField sigEnc s) + sigCount (sigField sigEnc t)) with
    | false => rfl
    | true => exact all_active_moment_steps j s t hpos hj ht hs ha
  exact ⟨concreteMomentLevelPairsSound hb hstep
    (fun t ht s hs => (packed_moment_pair_and_bound s t ht hs).1) t ht s hs,
    concreteMomentPredLevelBoundSound hb hstep
    (fun t ht s hs => (packed_moment_pair_and_bound s t ht hs).2) t ht s hs⟩

theorem solution (s t : ℕ) (hs : s < 272) (ht : t < 272) :
    treeAt 7 127 512 (2 ^ 512 - 1) pairT (triIdx s t) =
       facMomentNat 49 (sigOf sigEnc s) (sigOf sigEnc t) +
       (facMomentNat 50 (sigOf sigEnc s) (sigOf sigEnc t)).shiftLeft 256 ∧
    facMomentNat 49 (sigOf sigEnc s) (sigOf sigEnc t) < 2 ^ 256 := by
  rcases Nat.le_total s t with h | h
  · exact factorial_pair_lower s t ht h
  · rw [triIdx_comm s t, facMomentNat_comm 49, facMomentNat_comm 50]
    exact factorial_pair_lower t s hs h
