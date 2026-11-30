-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.exists_append_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:57:25.70688+00:00
-- url     : https://prove2.me/submissions/f8903fdd-12eb-467a-8bd0-a00a7322aa53

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
theorem _root_.solution {E : Submodule (𝓞 K) V} {a r : ℕ} (u0 : Fin a → V)
    (hu0 : LinearIndependent K u0) (hu0E : ∀ i, u0 i ∈ E) (w : Fin r → V) (hw : IsFrame K E w) :
    ∃ m, ∃ w' : Fin m → V, (∀ j, ∃ i, w' j = w i) ∧ IsFrame K E (Fin.append u0 w') := by
  classical
  unfold IsFrame at hw
  obtain ⟨hwE, -, hwspan⟩ := hw
  obtain ⟨b, hbt, hsb, hspan, hb⟩ := exists_linearIndepOn_id_extension
    (by first
      | exact hu0.linearIndepOn_id_range
      | exact (linearIndepOn_id_range_iff hu0.injective).2 hu0
      | exact hu0.to_subtype_range)
    (Set.subset_union_left : Set.range u0 ⊆ Set.range u0 ∪ Set.range w)
  have hTfin : (b \ Set.range u0).Finite := (Set.finite_range w).subset (by
    intro x hx
    rcases hbt hx.1 with h | h
    · exact absurd h hx.2
    · exact h)
  haveI := hTfin.fintype
  let e := (Fintype.equivFin (b \ Set.range u0 : Set V)).symm
  have hT : ∀ j, (e j : V) ∈ b ∧ (e j : V) ∉ Set.range u0 := fun j => (e j).2
  have hfrom : ∀ j, ∃ i, (e j : V) = w i := by
    intro j
    rcases hbt (hT j).1 with h | h
    · exact absurd h (hT j).2
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, hi.symm⟩
  refine ⟨Fintype.card (b \ Set.range u0 : Set V), fun j => (e j : V), hfrom, ?_⟩
  unfold IsFrame
  have hmemb : ∀ x, Fin.append u0 (fun j => (e j : V)) x ∈ b := by
    intro x
    induction x using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hsb ⟨i, rfl⟩
    | right j => rw [Fin.append_right]; exact (hT j).1
  have hinj : Function.Injective (Fin.append u0 (fun j => (e j : V))) := by
    intro x y hxy
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left i' =>
        rw [Fin.append_left, Fin.append_left] at hxy
        rw [hu0.injective hxy]
      | right j' =>
        rw [Fin.append_left, Fin.append_right] at hxy
        exact absurd ⟨i, hxy⟩ (hT j').2
    | right j =>
      induction y using Fin.addCases with
      | left i' =>
        rw [Fin.append_right, Fin.append_left] at hxy
        exact absurd ⟨i', hxy.symm⟩ (hT j).2
      | right j' =>
        rw [Fin.append_right, Fin.append_right] at hxy
        rw [e.injective (Subtype.ext hxy)]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    induction x using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hu0E i
    | right j =>
      rw [Fin.append_right]
      obtain ⟨i, hi⟩ := hfrom j
      rw [hi]
      exact hwE i
  · exact hb.comp (fun x => (⟨Fin.append u0 (fun j => (e j : V)) x, hmemb x⟩ : b))
      (fun x y h => hinj (congrArg Subtype.val h))
  · have hbr : b ⊆ Set.range (Fin.append u0 (fun j => (e j : V))) := by
      intro y hy
      by_cases hyu : y ∈ Set.range u0
      · obtain ⟨i, rfl⟩ := hyu
        exact ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩
      · refine ⟨Fin.natAdd _ (e.symm ⟨y, hy, hyu⟩), ?_⟩
        rw [Fin.append_right]
        simp
    intro x hx
    have h1 : x ∈ Submodule.span K (Set.range w) := hwspan hx
    have h2 : Submodule.span K (Set.range w) ≤ Submodule.span K b :=
      Submodule.span_le.2 fun y hy => hspan (Set.mem_union_right _ hy)
    exact Submodule.span_mono hbr (h2 h1)
end ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
