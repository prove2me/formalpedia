-- Prove2me | solution 1 for GlobalTheory.schwartz_submodule_multilinear_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:23.71889+00:00
-- url     : https://prove2.me/submissions/ad23275a-860b-49dd-a937-f19f1b56f8ea

import Mathlib
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialMultipleInSubmodule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (N : Submodule ℂ (SchwartzMap V ℂ)) (g : SchwartzMap V ℂ) (hg : g ∈ N)
    (hN : ∀ f ∈ N, ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ f₁ ∈ N, ∀ x, f₁ x = (ℓ x : ℂ) * f x) :
    ∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℂ),
      ∃ f ∈ N, ∀ x, f x = M (fun _ => x) * g x := by
  intro j
  induction j with
  | zero =>
    intro M
    refine ⟨M (fun _ => 0) • g, N.smul_mem _ hg, fun x => ?_⟩
    have h : (fun _ : Fin 0 => x) = (fun _ => 0) := Subsingleton.elim _ _
    rw [h, SchwartzMap.smul_apply, smul_eq_mul]
  | succ j ih =>
    intro M
    let b := Module.finBasis ℝ V
    have key : ∀ i, ∃ f ∈ N, ∀ x, f x = ((b.coord i x : ℝ) : ℂ) * ((M.curryLeft (b i)) (fun _ => x) * g x) := by
      intro i
      obtain ⟨f, hf, hfx⟩ := ih (M.curryLeft (b i))
      obtain ⟨f₁, hf₁, hf₁x⟩ := hN f hf (b.coord i)
      exact ⟨f₁, hf₁, fun x => by rw [hf₁x, hfx]⟩
    choose F hF hFx using key
    refine ⟨∑ i, F i, N.sum_mem (fun i _ => hF i), fun x => ?_⟩
    have hcons : (fun _ : Fin (j+1) => x) = Fin.cons x (fun _ : Fin j => x) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have hlin : M.curryLeft x = ∑ i, b.repr x i • M.curryLeft (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    have hx : M (fun _ => x) = ∑ i, ((b.coord i x : ℝ) : ℂ) * (M.curryLeft (b i)) (fun _ => x) := by
      rw [hcons, ← ContinuousMultilinearMap.curryLeft_apply, hlin, ContinuousMultilinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousMultilinearMap.smul_apply, Module.Basis.coord_apply, Complex.real_smul]
    have hs : (∑ i, F i) x = ∑ i, F i x := by
      simp
    rw [hs, hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hFx, mul_assoc]
end GlobalTheory
