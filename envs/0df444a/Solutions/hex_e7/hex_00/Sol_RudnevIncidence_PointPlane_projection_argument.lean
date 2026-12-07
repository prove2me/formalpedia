-- Prove2me | solution 1 for RudnevIncidence.PointPlane.projection_argument
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:10:19.37227+00:00
-- url     : https://prove2.me/submissions/d9aef54c-f31f-4622-acd7-2a8904250920

import Mathlib
import Definitions.hex_f5.hex_88.Def_RudnevIncidence_PointPlane_Setting

set_option autoImplicit false

namespace RudnevIncidence.PointPlane

open Classical Projectivization
open scoped LinearAlgebra.Projectivization

lemma proj_main {F : Type*} [Field F] [Infinite F]
    (𝓛 : Finset (Submodule F (Fin 5 → F))) (h𝓛 : ∀ W ∈ 𝓛, Module.finrank F W = 2) :
    ∃ f : (Fin 5 → F) →ₗ[F] (Fin 4 → F), Function.Surjective f ∧
      (∀ W ∈ 𝓛, Module.finrank F ↥(W.map f) = 2) ∧
      Set.InjOn (Submodule.map f) (𝓛 : Set (Submodule F (Fin 5 → F))) ∧
      ∀ W ∈ 𝓛, ∀ W' ∈ 𝓛, (W.map f ⊓ W'.map f = ⊥ ↔ W ⊓ W' = ⊥) := by
  -- the family of subspaces a projection centre must avoid
  let S : Option (𝓛 × 𝓛) → Submodule F (Fin 5 → F) := fun o =>
    match o with
    | none => ⊥
    | some (W, W') => W.1 ⊔ W'.1
  have hS : ∀ o, S o ≠ ⊤ := by
    intro o
    cases o with
    | none => exact bot_ne_top
    | some x =>
      obtain ⟨⟨W, hW⟩, ⟨W', hW'⟩⟩ := x
      intro h
      have h1 := Submodule.finrank_add_le_finrank_add_finrank W W'
      have h2 : Module.finrank F ↥(W ⊔ W') = 5 := by
        change Module.finrank F ↥(S (some (⟨W, hW⟩, ⟨W', hW'⟩))) = 5
        rw [h, finrank_top, Module.finrank_fin_fun]
      rw [h2, h𝓛 W hW, h𝓛 W' hW'] at h1
      omega
  obtain ⟨p, hp⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S hS
  have hp0 : p ≠ 0 := fun h => hp none (by rw [h]; exact Submodule.zero_mem _)
  let K := F ∙ p
  have hdim : Module.finrank F ((Fin 5 → F) ⧸ K) = Module.finrank F (Fin 4 → F) := by
    have := Submodule.finrank_quotient_add_finrank K
    rw [finrank_span_singleton hp0, Module.finrank_fin_fun] at this
    rw [Module.finrank_fin_fun]; omega
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  let f : (Fin 5 → F) →ₗ[F] (Fin 4 → F) := e.toLinearMap ∘ₗ K.mkQ
  have hf0 : ∀ w, f w = 0 ↔ ∃ a : F, a • p = w := by
    intro w
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, K,
      Submodule.mem_span_singleton]
  have hkey : ∀ W ∈ 𝓛, ∀ W' ∈ 𝓛, ∀ w ∈ W ⊔ W', f w = 0 → w = 0 := by
    intro W hW W' hW' w hw h
    obtain ⟨a, rfl⟩ := (hf0 w).1 h
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      apply hp (some (⟨W, hW⟩, ⟨W', hW'⟩))
      have : p = a⁻¹ • (a • p) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hw
  have hdiff : ∀ W ∈ 𝓛, ∀ W' ∈ 𝓛, ∀ w ∈ W, ∀ w' ∈ W', f w = f w' → w = w' := by
    intro W hW W' hW' w hw w' hw' h
    have := hkey W hW W' hW' (w - w')
      (Submodule.sub_mem _ (Submodule.mem_sup_left hw) (Submodule.mem_sup_right hw'))
      (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.1 this
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := K.mkQ_surjective (e.symm y)
    refine ⟨x, ?_⟩
    change e (K.mkQ x) = y
    rw [hx, LinearEquiv.apply_symm_apply]
  · intro W hW
    have hinj : Function.Injective (f ∘ₗ W.subtype) := by
      intro x y h
      exact Subtype.ext (hdiff W hW W hW x x.2 y y.2 h)
    rw [← h𝓛 W hW, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp,
      Submodule.range_subtype]
  · intro W hW W' hW' h
    have hle : ∀ (A : Submodule F (Fin 5 → F)) (hA : A ∈ 𝓛) (B : Submodule F (Fin 5 → F))
        (hB : B ∈ 𝓛), A.map f = B.map f → A ≤ B := by
      intro A hA B hB hAB w hw
      have : f w ∈ B.map f := hAB ▸ Submodule.mem_map_of_mem hw
      obtain ⟨w', hw', he⟩ := Submodule.mem_map.1 this
      rw [hdiff A hA B hB w hw w' hw' he.symm]
      exact hw'
    exact le_antisymm (hle W hW W' hW' h) (hle W' hW' W hW h.symm)
  · intro W hW W' hW'
    simp only [Submodule.eq_bot_iff, Submodule.mem_inf]
    constructor
    · intro h x ⟨hx, hx'⟩
      have := h (f x) ⟨Submodule.mem_map_of_mem hx, Submodule.mem_map_of_mem hx'⟩
      exact hkey W hW W' hW' x (Submodule.mem_sup_left hx) this
    · intro h y ⟨hy, hy'⟩
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      obtain ⟨w', hw', he⟩ := Submodule.mem_map.1 hy'
      have hww := hdiff W hW W' hW' w hw w' hw' he.symm
      subst hww
      rw [h w ⟨hw, hw'⟩, map_zero]

end RudnevIncidence.PointPlane

open RudnevIncidence.PointPlane in
theorem solution {F : Type*} [Field F] [Infinite F]
    (𝓛 : Finset (Submodule F (Fin 5 → F))) (h𝓛 : ∀ W ∈ 𝓛, Module.finrank F W = 2) :
    ∃ f : (Fin 5 → F) →ₗ[F] (Fin 4 → F), Function.Surjective f ∧
      (∀ W ∈ 𝓛, Module.finrank F ↥(W.map f) = 2) ∧
      Set.InjOn (Submodule.map f) (𝓛 : Set (Submodule F (Fin 5 → F))) ∧
      ∀ W ∈ 𝓛, ∀ W' ∈ 𝓛, (W.map f ⊓ W'.map f = ⊥ ↔ W ⊓ W' = ⊥) :=
  proj_main 𝓛 h𝓛

#print axioms solution
