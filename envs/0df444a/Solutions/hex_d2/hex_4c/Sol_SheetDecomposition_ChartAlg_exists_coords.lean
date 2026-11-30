-- Prove2me | solution 1 for SheetDecomposition.ChartAlg.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:12:34.596919+00:00
-- url     : https://prove2.me/submissions/07b4a776-46f0-4ca9-b870-f0480e9a8728

import Mathlib
import Definitions.hex_a8.hex_f5.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartAlg
open MvPolynomial Filter Topology
namespace SheetDecomposition.ChartAlg
theorem _root_.solution {σ : Type} [Fintype σ] {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L : E →ₗ[ℂ] (σ → ℂ)) (hL : Function.Injective L) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → σ), Fintype.card κ = Module.finrank ℂ E ∧
      Function.Surjective (fun (x : E) (k : κ) => L x (a k)) := by
  classical
  let f : σ → Module.Dual ℂ E := fun s => (LinearMap.proj s).comp L
  have hproj : Submodule.span ℂ (Set.range fun s : σ => (LinearMap.proj s : (σ → ℂ) →ₗ[ℂ] ℂ)) = ⊤ := by
    refine eq_top_iff.2 fun φ _ => ?_
    have hφ : φ = ∑ s, φ (Pi.single s 1) • (LinearMap.proj s : (σ → ℂ) →ₗ[ℂ] ℂ) := by
      refine LinearMap.pi_ext fun i c => ?_
      have hsc : (Pi.single i c : σ → ℂ) = c • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      simp [hsc, Pi.single_apply, mul_comm]
    rw [hφ]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have htop : Submodule.span ℂ (Set.range f) = ⊤ := by
    have hr : Set.range f = L.dualMap '' Set.range fun s : σ => (LinearMap.proj s : (σ → ℂ) →ₗ[ℂ] ℂ) := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image, hproj, Submodule.map_top, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_eq_bot.2 hL, Submodule.dualAnnihilator_bot]
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range f)
  have : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  have hbtop : Submodule.span ℂ b = ⊤ := hspan.trans htop
  let a : b → σ := fun k => (hb k.2).choose
  have ha : ∀ k : b, f (a k) = k := fun k => (hb k.2).choose_spec
  refine ⟨b, inferInstance, a, ?_, ?_⟩
  · have B := Module.Basis.mk hli (by rw [Subtype.range_coe, hbtop])
    rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]
  · let T : E →ₗ[ℂ] (b → ℂ) := LinearMap.pi fun k => (k : Module.Dual ℂ E)
    have hT : ∀ x, T x = fun k => L x (a k) := by
      intro x; funext k
      show (k : Module.Dual ℂ E) x = L x (a k)
      rw [← ha k]; rfl
    have hinj : Function.Injective T := by
      refine (injective_iff_map_eq_zero T).2 fun x hx => ?_
      have h0 : ∀ φ : Module.Dual ℂ E, φ x = 0 := by
        intro φ
        have hφ : φ ∈ Submodule.span ℂ b := hbtop ▸ Submodule.mem_top
        induction hφ using Submodule.span_induction with
        | mem ψ hψ => exact congrFun hx ⟨ψ, hψ⟩
        | zero => rfl
        | add ψ χ _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
        | smul c ψ _ h => rw [LinearMap.smul_apply, h, smul_zero]
      exact (Module.forall_dual_apply_eq_zero_iff ℂ x).1 h0
    have hsurjT : Function.Surjective T := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
      have B := Module.Basis.mk hli (by rw [Subtype.range_coe, hbtop])
      rw [Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]
    intro y
    obtain ⟨x, hx⟩ := hsurjT y
    exact ⟨x, (hT x).symm.trans hx⟩
end SheetDecomposition.ChartAlg
