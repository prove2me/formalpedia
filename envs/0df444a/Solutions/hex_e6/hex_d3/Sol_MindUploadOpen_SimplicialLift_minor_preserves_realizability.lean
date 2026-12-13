-- Prove2me | solution 1 for MindUploadOpen.SimplicialLift.minor_preserves_realizability
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:05:09.975019+00:00
-- url     : https://prove2.me/submissions/49a057d1-d844-4c2d-8adc-63116215655b

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift

lemma Q14_key {n m : ℕ} (C : Code n) (D : Code m) (hC : ∅ ∈ C) (f : D → C)
    (hf : IsMorphism D C f) (i : Fin n) :
    ∃ (b : Bool) (s : Finset (Fin m)), ∀ e : D, i ∈ (f e).val ↔ (b = true ∧ s ⊆ e.val) := by
  have hT : ProperTrunk C (Trunk C {i}) := by
    refine ⟨Or.inr ⟨{i}, rfl⟩, ?_⟩
    intro h
    have : (⟨∅, hC⟩ : C) ∈ Trunk C {i} := by rw [h]; trivial
    simp [Trunk] at this
  have hmem : ∀ e : D, e ∈ f ⁻¹' (Trunk C {i}) ↔ i ∈ (f e).val := by
    intro e; simp [Trunk]
  rcases (hf _ hT).1 with h | ⟨s, hs⟩
  · refine ⟨false, ∅, fun e => ?_⟩
    have := hmem e
    rw [h] at this
    simp at this
    simp [this]
  · refine ⟨true, s, fun e => ?_⟩
    rw [← hmem e, hs]
    simp [Trunk]

lemma Q14_code {n m d : ℕ} (C : Code n) (D : Code m) (f : D → C)
    (hsurj : Function.Surjective f)
    (b : Fin n → Bool) (s : Fin n → Finset (Fin m))
    (hbs : ∀ i, ∀ e : D, i ∈ (f e).val ↔ (b i = true ∧ s i ⊆ e.val))
    (U : Fin m → Set (Space d)) (hU : codeOf U = D) :
    codeOf (fun i => if b i = true then ⋂ j ∈ s i, U j else ∅) = C := by
  classical
  have hx : ∀ x : Space d, ∃ e : D, ∀ i,
      (x ∈ (if b i = true then ⋂ j ∈ s i, U j else ∅) ↔ i ∈ (f e).val) := by
    intro x
    let c : Finset (Fin m) := Finset.univ.filter (fun j => x ∈ U j)
    have hc : c ∈ D := by
      rw [← hU]; exact ⟨x, fun j => by simp [c]⟩
    refine ⟨⟨c, hc⟩, fun i => ?_⟩
    rw [hbs i]
    by_cases hb : b i = true
    · simp only [hb, if_true, true_and, Set.mem_iInter]
      constructor
      · intro h j hj; simp [c]; exact h j hj
      · intro h j hj; have := h hj; simpa [c] using this
    · simp [hb]
  ext t
  constructor
  · rintro ⟨x, hx'⟩
    obtain ⟨e, he⟩ := hx x
    have : t = (f e).val := by
      ext i; rw [← hx' i, he i]
    rw [this]; exact (f e).2
  · intro ht
    obtain ⟨e, he⟩ := hsurj ⟨t, ht⟩
    have he2 : e.val ∈ codeOf U := by rw [hU]; exact e.2
    obtain ⟨x, hxU⟩ := he2
    refine ⟨x, fun i => ?_⟩
    have ht' : t = (f e).val := by rw [he]
    rw [ht', hbs i]
    by_cases hb : b i = true
    · simp only [hb, if_true, true_and, Set.mem_iInter]
      constructor
      · intro h j hj; exact (hxU j).1 (h j hj)
      · intro h j hj; exact (hxU j).2 (h hj)
    · simp [hb]

theorem solution
    (n m d : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (C : Code n) (D : Code m) (hC : ∅ ∈ C) (hD : ∅ ∈ D)
    (hminor : IsMinor C D) :
    (OpenConvexIn m d D → OpenConvexIn n d C) ∧
    (ClosedConvexIn m d D → ClosedConvexIn n d C) ∧
    (IntersectionComplete D → IntersectionComplete C) := by
  classical
  obtain ⟨f, hf, hsurj⟩ := hminor
  choose b s hbs using Q14_key C D hC f hf
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨U, hU, hcode⟩
    refine ⟨_, fun i => ?_, Q14_code C D f hsurj b s hbs U hcode⟩
    by_cases hb : b i = true
    · simp only [hb, if_true]
      exact ⟨isOpen_biInter_finset (fun j _ => (hU j).1),
        convex_iInter₂ (fun j _ => (hU j).2)⟩
    · simp only [hb]; exact ⟨isOpen_empty, convex_empty⟩
  · rintro ⟨U, hU, hcode⟩
    refine ⟨_, fun i => ?_, Q14_code C D f hsurj b s hbs U hcode⟩
    by_cases hb : b i = true
    · simp only [hb, if_true]
      exact ⟨isClosed_iInter (fun j => isClosed_iInter (fun _ => (hU j).1)),
        convex_iInter₂ (fun j _ => (hU j).2)⟩
    · simp only [hb]; exact ⟨isClosed_empty, convex_empty⟩
  · intro hD' a ha c hc
    obtain ⟨a', ha'⟩ := hsurj ⟨a, ha⟩
    obtain ⟨c', hc'⟩ := hsurj ⟨c, hc⟩
    have hi := hD' a'.1 a'.2 c'.1 c'.2
    have ha2 : (f a').val = a := by rw [ha']
    have hc2 : (f c').val = c := by rw [hc']
    have : a ∩ c = (f ⟨a'.1 ∩ c'.1, hi⟩).val := by
      ext i
      rw [Finset.mem_inter, hbs i, ← ha2, ← hc2, hbs i, hbs i]
      simp only [Finset.subset_inter_iff]
      tauto
    rw [this]; exact (f _).2
