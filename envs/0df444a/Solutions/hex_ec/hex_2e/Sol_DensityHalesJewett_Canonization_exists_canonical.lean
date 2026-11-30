-- Prove2me | solution 1 for DensityHalesJewett.Canonization.exists_canonical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:46.333892+00:00
-- url     : https://prove2.me/submissions/800021a6-d7c2-45ec-8c2a-848d99b84b33

module
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sum
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Theorems.hex_3a.hex_43.Thm_DensityHalesJewett_Subspace_wordMap_consLine
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


section
@[expose] public section
open Finset
open Combinatorics
namespace DensityHalesJewett
namespace Line
variable {α ι : Type*}
end Line
namespace Subspace
variable {α η θ ι : Type*}
end Subspace
namespace Canonization
variable {α : Type*}
open Subspace
private lemma exists_canonical_aux (α : Type*) [Finite α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∀ (P S : Type) [Finite P] [Finite S], ∃ (B : Type) (_ : Finite B),
      ∀ χ : (P → Option α) → (B → Option α) → (S → Option α) → C,
        ∃ V : Combinatorics.Subspace (Fin ℓ) α B,
          ∀ (p : P → Option α) (s : S → Option α) (x y : Fin ℓ → Option α),
            SameSupport x y → χ p (wordMap V x) s = χ p (wordMap V y) s := by
  induction ℓ with
  | zero =>
    intro P S _ _
    refine ⟨PEmpty, inferInstance, ?_⟩
    intro χ
    refine ⟨⟨PEmpty.elim, ?_⟩, ?_⟩
    · intro e
      exact e.elim0
    · intro p s _ _ _
      exact congrArg (fun w ↦ χ p w s) (funext fun i ↦ i.elim)
  | succ ℓ ih =>
    intro P S _ _
    obtain ⟨B, _, hB⟩ := ih P (Unit ⊕ S)
    obtain ⟨B', _, hB'⟩ := Combinatorics.Line.exists_mono_in_high_dimension α
      ((P → Option α) → (B → Option α) → (S → Option α) → C)
    refine ⟨B ⊕ B', inferInstance, ?_⟩
    intro χ
    obtain ⟨l, prof, hprof⟩ := hB' fun u p b s ↦ χ p (Sum.elim b (some ∘ u)) s
    have hprof' : ∀ (a : α) (p : P → Option α) (b : B → Option α) (s : S → Option α),
        χ p (Sum.elim b (some ∘ l a)) s = prof p b s :=
      fun a p b s ↦ congrFun (congrFun (congrFun (hprof a) p) b) s
    obtain ⟨V, hV⟩ := hB fun p b q ↦
      χ p (Sum.elim b (Line.fillOption l (q (Sum.inl ())))) fun s ↦ q (Sum.inr s)
    refine ⟨consLine V l, ?_⟩
    intro p s x y hxy
    rw [wordMap_consLine, wordMap_consLine]
    apply Eq.trans (hV p (Sum.elim (fun _ ↦ x 0) s) (fun i ↦ x i.succ) (fun i ↦ y i.succ)
      fun i ↦ hxy i.succ)
    simp only [Sum.elim_inl, Sum.elim_inr]
    cases hx : x 0 with
    | none => rw [(hxy 0).1 hx]
    | some a =>
      cases hy : y 0 with
      | none => simp [(hxy 0).2 hy] at hx
      | some b =>
        rw [Line.fillOption_some, Line.fillOption_some, hprof' a, hprof' b]
end Canonization
end DensityHalesJewett
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Canonization
variable {α : Type*}
open Subspace
namespace DensityHalesJewett.Canonization
theorem _root_.solution (α : Type*) [Finite α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∃ N : ℕ, ∀ χ : (Fin N → Option α) → C,
      ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin N),
        ∀ x y : Fin ℓ → Option α, SameSupport x y → χ (wordMap V x) = χ (wordMap V y) := by
  obtain ⟨B, _, hB⟩ := exists_canonical_aux α C ℓ PEmpty PEmpty
  have := Fintype.ofFinite B
  refine ⟨Fintype.card B, ?_⟩
  intro χ
  obtain ⟨V, hV⟩ := hB fun _ w _ ↦ χ (w ∘ (Fintype.equivFin B).symm)
  have hw (z : Fin ℓ → Option α) :
      wordMap (V.reindex (Equiv.refl _) (Equiv.refl _) (Fintype.equivFin B)) z
        = wordMap V z ∘ (Fintype.equivFin B).symm := by
    funext i
    cases h : V.idxFun ((Fintype.equivFin B).symm i) <;>
      simp [wordMap, Combinatorics.Subspace.reindex, h]
  refine ⟨V.reindex (Equiv.refl _) (Equiv.refl _) (Fintype.equivFin B), ?_⟩
  intro x y hxy
  rw [hw x, hw y]
  exact hV PEmpty.elim PEmpty.elim x y hxy
end DensityHalesJewett.Canonization
