-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Contin.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:10.545112+00:00
-- url     : https://prove2.me/submissions/cb289487-2d47-4873-a49c-a93ce7d2837f

import Mathlib
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ee.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparating
import Theorems.hex_0c.hex_29.Thm_GlobalTheory_ThK_Dbl_Contin_exists_finset_separating
import Theorems.hex_7e.hex_27.Thm_GlobalTheory_ThK_Dbl_Contin_inSpan_iff_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Contin
namespace GlobalTheory.ThK.Dbl.Contin
theorem _root_.solution : ∀ {G : Type} [Group G] (Ω Ω₁ : Set ℂ) (s₀ : ℂ) (W₀ : Submodule ℂ (G → ℂ)) (f f' : G → ℂ) (u u' : ℂ → G → ℂ),
    IsOpen Ω → IsPreconnected Ω → s₀ ∈ Ω → IsOpen Ω₁ → Ω₁.Nonempty → Ω₁ ⊆ Ω → FiniteDimensional ℂ W₀ →
    (∀ h, DifferentiableOn ℂ (fun s => u s h) Ω) → (∀ h, DifferentiableOn ℂ (fun s => u' s h) Ω) →
    (∀ s ∈ Ω, u s ∈ W₀ ∧ u' s ∈ W₀) → (∀ s ∈ Ω₁, GlobalTheory.ThK.Dbl.InSpan f f' (u s) (u' s)) →
    GlobalTheory.ThK.Dbl.InSpan f f' (u s₀) (u' s₀) := by
  intro G _ Ω Ω₁ s₀ W₀ f f' u u' hΩ hconn hs₀ hΩ₁ hne hsub hfin hu hu' hW hspan
  classical
  set D : Submodule ℂ ((G → ℂ) × (G → ℂ)) := Submodule.span ℂ
      (Set.range fun y : G => ((fun h => f (h * y)), (fun h => f' (h * y)))) with hDdef
  have hD : ∀ w w', InSpan f f' w w' ↔ (w, w') ∈ D := fun w w' => inSpan_iff_mem_span f f' w w'
  set V : Submodule ℂ ((G → ℂ) × (G → ℂ)) := W₀.prod W₀ with hVdef
  have hVr : LinearMap.range (W₀.subtype.prodMap W₀.subtype) = V := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype]
  haveI : FiniteDimensional ℂ V := LinearEquiv.finiteDimensional (LinearEquiv.ofEq _ _ hVr)
  let ev : G ⊕ G → ((G → ℂ) × (G → ℂ)) →ₗ[ℂ] ℂ := Sum.elim
    (fun h => (LinearMap.proj h) ∘ₗ LinearMap.fst ℂ _ _) (fun h => (LinearMap.proj h) ∘ₗ LinearMap.snd ℂ _ _)
  have hsep : ∀ v ∈ V, (∀ i, ev i v = 0) → v = 0 := by
    intro v _ h0
    ext x
    · simpa [ev] using h0 (Sum.inl x)
    · simpa [ev] using h0 (Sum.inr x)
  obtain ⟨P, hP⟩ := exists_finset_separating V ev hsep
  let T : ((G → ℂ) × (G → ℂ)) →ₗ[ℂ] (P → ℂ) := LinearMap.pi fun i => ev i
  have hT : ∀ p i, T p i = ev i p := fun p i => rfl
  let S' : Submodule ℂ (P → ℂ) := (D ⊓ V).map T
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S'
  let q : (P → ℂ) →ₗ[ℂ] C := Submodule.projectionOnto C S' hC.symm
  have hq : ∀ x, q x = 0 ↔ x ∈ S' := by
    intro x
    rw [← LinearMap.mem_ker]
    show x ∈ LinearMap.ker (Submodule.projectionOnto C S' hC.symm) ↔ _
    rw [Submodule.ker_projectionOnto]
  let Lc : (P → ℂ) →L[ℂ] (P → ℂ) := LinearMap.toContinuousLinearMap (C.subtype ∘ₗ q)
  let F : ℂ → (P → ℂ) := fun s => Lc (T (u s, u' s))
  have hΦ : DifferentiableOn ℂ (fun s => T (u s, u' s)) Ω := by
    rw [differentiableOn_pi]
    intro i
    rcases i with ⟨i | i, _⟩
    · simpa [hT, ev] using hu i
    · simpa [hT, ev] using hu' i
  have hF : DifferentiableOn ℂ F Ω := fun s hs =>
    Lc.differentiableAt.comp_differentiableWithinAt s (hΦ s hs)
  have hF0 : ∀ s ∈ Ω₁, F s = 0 := by
    intro s hs
    have hmem : T (u s, u' s) ∈ S' :=
      Submodule.mem_map_of_mem ⟨(hD _ _).1 (hspan s hs), hW s (hsub hs)⟩
    simp only [F, Lc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype]
    rw [(hq _).2 hmem]; rfl
  obtain ⟨z₀, hz₀⟩ := hne
  have hev : F =ᶠ[𝓝 z₀] 0 :=
    Filter.eventually_of_mem (hΩ₁.mem_nhds hz₀) fun s hs => hF0 s hs
  have hEq := (hF.analyticOnNhd hΩ).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
    (hsub hz₀) hev
  have hFs₀ : F s₀ = 0 := hEq hs₀
  have hmem : T (u s₀, u' s₀) ∈ S' := by
    rw [← hq]
    simp only [F, Lc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype] at hFs₀
    exact Subtype.ext hFs₀
  obtain ⟨k, ⟨hkD, hkV⟩, hk⟩ := Submodule.mem_map.1 hmem
  have hdiff : (u s₀, u' s₀) - k = 0 := by
    apply hP _ (V.sub_mem ⟨(hW s₀ hs₀).1, (hW s₀ hs₀).2⟩ hkV)
    intro i hi
    have := congrFun hk ⟨i, hi⟩
    rw [hT, hT] at this
    rw [map_sub, ← this, sub_self]
  rw [sub_eq_zero] at hdiff
  rw [hD, hdiff]; exact hkD
end GlobalTheory.ThK.Dbl.Contin
