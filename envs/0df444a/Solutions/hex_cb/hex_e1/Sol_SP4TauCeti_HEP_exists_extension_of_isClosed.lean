-- Prove2me | solution 1 for SP4TauCeti.HEP_exists_extension_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-29T11:29:39.036898+00:00
-- url     : https://prove2.me/submissions/2aaab425-81a9-4864-b63b-788dde7c26f8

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
  -- the two closed pieces of the mapping cylinder `Z = (I × A) ∪ ({0} × X)`
  set S₁ : Set (I × X) := (univ : Set I) ×ˢ A with hS₁
  set S₂ : Set (I × X) := ({0} : Set I) ×ˢ (univ : Set X) with hS₂
  have hS₁c : IsClosed S₁ := isClosed_univ.prod hA
  have hS₂c : IsClosed S₂ := isClosed_singleton.prod isClosed_univ
  -- the map `Z → Y` glued from `H` and `f`
  let φ : I × X → Y := fun p => if hp : p.2 ∈ A then H (p.1, ⟨p.2, hp⟩) else f p.2
  have hφ₁ : ContinuousOn φ S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : S₁.domRestrict φ = fun p : S₁ => H (p.1.1, ⟨p.1.2, p.2.2⟩) := by
      funext p
      simp [φ, Set.domRestrict, p.2.2]
    rw [this]
    fun_prop
  have hφ₂ : ContinuousOn φ S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : S₂.domRestrict φ = fun p : S₂ => f p.1.2 := by
      funext p
      obtain ⟨⟨t, x⟩, ht, -⟩ := p
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      by_cases hx : x ∈ A
      · simp [φ, Set.domRestrict, hx, hH ⟨x, hx⟩]
      · simp [φ, Set.domRestrict, hx]
    rw [this]
    fun_prop
  have hφ : ContinuousOn φ (S₁ ∪ S₂) := hφ₁.union_of_isClosed hφ₂ hS₁c hS₂c
  -- apply HEP with the universal target `Z`, which lives in universe `u`
  let Z : Type u := ↥(S₁ ∪ S₂)
  let f₀ : C(X, Z) :=
    ⟨fun x => ⟨(0, x), Or.inr ⟨rfl, trivial⟩⟩, by fun_prop⟩
  let H₀ : C(I × A, Z) :=
    ⟨fun p => ⟨(p.1, (p.2 : X)), Or.inl ⟨trivial, p.2.2⟩⟩, by fun_prop⟩
  obtain ⟨G₀, hG₀0, hG₀A⟩ := h f₀ H₀ (fun a => rfl)
  have hcont : Continuous (fun p : I × X => φ (G₀ p : I × X)) :=
    hφ.comp_continuous (continuous_subtype_val.comp G₀.continuous) (fun p => (G₀ p).2)
  refine ⟨⟨fun p => φ (G₀ p : I × X), hcont⟩, ?_, ?_⟩
  · intro x
    have hx : (G₀ (0, x) : I × X) = (0, x) := congrArg Subtype.val (hG₀0 x)
    simp only [ContinuousMap.coe_mk, hx]
    by_cases hxA : x ∈ A
    · simp [φ, hxA, hH ⟨x, hxA⟩]
    · simp [φ, hxA]
  · intro t a
    have ha : (G₀ (t, a) : I × X) = (t, (a : X)) := congrArg Subtype.val (hG₀A t a)
    simp only [ContinuousMap.coe_mk, ha]
    simp [φ, a.2]
