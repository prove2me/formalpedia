-- Prove2me | solution 1 for SingleMachinePrec.IntervalChromatic.monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:08:43.258854+00:00
-- url     : https://prove2.me/submissions/6b8cea18-ae56-41cf-9363-3df5b119382f

import Definitions.hex_6e.hex_46.Def_SingleMachinePrec_IntervalChromatic_CanonicalOrder
import Mathlib.Order.Extension.Linear

namespace SingleMachinePrec.IntervalChromatic
namespace Restriction

private def includeInterval {n : ℕ} (s : Interval n) : Interval (n+1) :=
  ⟨s.val.map Fin.castSuccEmb, by simpa using s.property⟩

private theorem include_inj {n : ℕ} : Function.Injective (@includeInterval n) := by
  intro x y h
  apply Subtype.ext
  exact Finset.map_injective _ (congrArg Subtype.val h)

private theorem include_order {n : ℕ} (x y : Interval n) :
    I (n+1) (includeInterval x) (includeInterval y) ↔ I n x y := by
  constructor
  · rintro (h | h)
    · exact Or.inl (include_inj h)
    · right
      intro a ha b hb
      exact h _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩) _ (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      intro a ha b hb
      change a ∈ x.val.map Fin.castSuccEmb at ha
      change b ∈ y.val.map Fin.castSuccEmb at hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      exact h i hi j hj

private def includePair {n : ℕ} (u : IncomparablePair (I n)) : IncomparablePair (I (n+1)) :=
  ⟨(includeInterval u.val.1, includeInterval u.val.2),
    fun h => u.property.1 ((include_order _ _).mp h),
    fun h => u.property.2 ((include_order _ _).mp h)⟩

private theorem reversible_of_incomparable {α : Type*} {P : α → α → Prop}
    [IsPartialOrder α P] (u : IncomparablePair P) : Reversible P u := by
  let x := u.val.1
  let y := u.val.2
  have hxy : ¬ P x y := u.property.1
  let R (a b : α) := P a b ∨ P a y ∧ P x b
  let _ : IsPartialOrder α R := {
    refl := fun a => Or.inl (refl a)
    trans := by
      rintro a b c (h | ⟨ha,hb⟩) (j | ⟨jb,jc⟩)
      · exact Or.inl (_root_.trans h j)
      · exact Or.inr ⟨_root_.trans h jb, jc⟩
      · exact Or.inr ⟨ha, _root_.trans hb j⟩
      · exact Or.inr ⟨ha,jc⟩
    antisymm := by
      rintro a b (h | ⟨ha,hb⟩) (j | ⟨jb,ja⟩)
      · exact antisymm h j
      · exact (hxy (_root_.trans ja (_root_.trans h jb))).elim
      · exact (hxy (_root_.trans hb (_root_.trans j ha))).elim
      · exact (hxy (_root_.trans hb jb)).elim }
  obtain ⟨L,hL,he⟩ := extend_partialOrder R
  exact ⟨L, ⟨hL, fun _ _ h => he _ _ (Or.inl h)⟩, he y x (Or.inr ⟨refl y, refl x⟩)⟩

private theorem include_edge {n : ℕ} {u v : IncomparablePair (I n)} (h : G (I n) u v) :
    G (I (n+1)) (includePair u) (includePair v) := by
  refine ⟨?_, reversible_of_incomparable _, reversible_of_incomparable _, ?_⟩
  · intro eq
    apply h.1
    apply Subtype.ext
    exact Prod.ext (include_inj (congrArg (fun z => z.val.1) eq))
      (include_inj (congrArg (fun z => z.val.2) eq))
  · rintro ⟨L, ⟨hL, he⟩, hu, hv⟩
    let S (a b : Interval n) := L (includeInterval a) (includeInterval b)
    have hs : IsLinearOrder (Interval n) S := {
      refl := fun a => hL.refl _
      antisymm := fun a b hab hba => include_inj (hL.antisymm _ _ hab hba)
      trans := fun a b c hab hbc => hL.trans _ _ _ hab hbc
      total := fun a b => hL.total _ _ }
    exact h.2.2.2 ⟨S, ⟨hs, fun a b hab => he _ _ ((include_order a b).mpr hab)⟩, hu, hv⟩

end Restriction
end SingleMachinePrec.IntervalChromatic

open SingleMachinePrec.IntervalChromatic in
theorem solution (n k : ℕ) (_hn : 2 ≤ n) : Colorable (n+1) k → Colorable n k := by
  rintro ⟨c, hc⟩
  exact ⟨fun u => c (Restriction.includePair u), fun u v h => hc _ _ (Restriction.include_edge h)⟩

