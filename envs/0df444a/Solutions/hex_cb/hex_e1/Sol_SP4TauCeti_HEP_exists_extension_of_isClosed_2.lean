-- Prove2me | solution 2 for SP4TauCeti.HEP_exists_extension_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-11-29T11:40:56.712252+00:00
-- url     : https://prove2.me/submissions/c66ff3d8-90da-41bf-a108-efa10c7e6070

import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_4b.hex_37.Def_SP4TauCetiHEP

set_option autoImplicit false

open scoped ContinuousMap unitInterval
open ContinuousMap Metric Set Topology Topology.RelCWComplex unitInterval

universe u v

theorem solution {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    (h : SP4TauCeti.HasHomotopyExtensionProperty A) {Y : Type v} [TopologicalSpace Y]
    (f : C(X, Y)) (H : C(I × A, Y)) (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) := by
  classical
  -- The subspace `M = {0} × X ∪ I × A` of the cylinder; it lies in the universe of `X`.
  let M : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ A}
  let f₀ : C(X, M) := ⟨fun x => ⟨((0 : I), x), Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let H₀ : C(I × A, M) := ⟨fun p => ⟨(p.1, (p.2 : X)), Or.inr p.2.2⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  -- HEP with target `M` gives a retraction `R` of the cylinder onto `M`.
  obtain ⟨R, hR0, hRA⟩ := h f₀ H₀ (fun _ => rfl)
  -- The map on the cylinder that is `H` over `A` and `f` elsewhere.
  let Φ : I × X → Y := fun p => if hp : p.2 ∈ A then H (p.1, ⟨p.2, hp⟩) else f p.2
  have hΦ0 : ∀ x : X, Φ ((0 : I), x) = f x := by
    intro x
    show (if hp : x ∈ A then H ((0 : I), ⟨x, hp⟩) else f x) = f x
    by_cases hx : x ∈ A
    · rw [dif_pos hx]
      exact hH ⟨x, hx⟩
    · rw [dif_neg hx]
  have hΦA : ∀ (t : I) (a : A), Φ (t, (a : X)) = H (t, a) := by
    intro t a
    show (if hp : (a : X) ∈ A then H (t, ⟨(a : X), hp⟩) else f a) = H (t, a)
    exact dif_pos a.2
  -- `Φ` is continuous on the two closed pieces of `M`, hence on `M` (pasting lemma).
  have hcl0 : IsClosed {p : I × X | p.1 = 0} := isClosed_eq continuous_fst continuous_const
  have hclA : IsClosed {p : I × X | p.2 ∈ A} := hA.preimage continuous_snd
  have hon0 : ContinuousOn Φ {p : I × X | p.1 = 0} := by
    refine (f.continuous.comp continuous_snd).continuousOn.congr ?_
    rintro ⟨t, x⟩ (ht : t = 0)
    subst ht
    exact hΦ0 x
  have honA : ContinuousOn Φ {p : I × X | p.2 ∈ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : ({p : I × X | p.2 ∈ A}.domRestrict Φ) =
        fun q : {p : I × X | p.2 ∈ A} => H (q.1.1, ⟨q.1.2, q.2⟩) := by
      funext q
      exact dif_pos q.2
    rw [hres]
    exact H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun q => q.2)))
  have hM : ContinuousOn Φ M := hon0.union_of_isClosed honA hcl0 hclA
  -- The extension is `Φ ∘ R`.
  refine ⟨⟨fun p => Φ (R p), hM.comp_continuous (continuous_subtype_val.comp R.continuous)
    (fun p => (R p).2)⟩, ?_, ?_⟩
  · intro x
    show Φ (R ((0 : I), x)) = f x
    rw [hR0 x]
    exact hΦ0 x
  · intro t a
    show Φ (R (t, (a : X))) = H (t, a)
    rw [hRA t a]
    exact hΦA t a
