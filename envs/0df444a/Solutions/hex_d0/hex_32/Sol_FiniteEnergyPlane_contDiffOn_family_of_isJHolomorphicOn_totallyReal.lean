-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_family_of_isJHolomorphicOn_totallyReal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:35:54.420764+00:00
-- url     : https://prove2.me/submissions/f13f2cb8-9eb8-42f0-9ccb-312eaa15cf5f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_54.hex_9f.Thm_FiniteEnergyPlane_exists_deriv_sequence_of_clm_family
import Theorems.hex_fd.hex_d2.Thm_FiniteEnergyPlane_contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary



set_option autoImplicit false
namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem contDiffOn_family_of_isJHolomorphicOn_totallyReal_aux {E F G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (Φ : ℂ × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ B))
    (L : ℂ → Y →L[ℝ] G) (L' : ℂ → Y →L[ℝ] (ℂ →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, fderivWithin ℝ (fun z => L z y) (closedBall 0 1) z = L' z y)
    (hLC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1, L z (γ τ) ∈ B ∧ Φ (z, L z (γ τ)) ∈ O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, L z (γ τ))))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, Φ (z, L z (γ τ)) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1))) (I ×ˢ closedBall 0 1) := by
  have hSu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  obtain ⟨w, h0, hw⟩ := exists_deriv_sequence_of_clm_family (closedBall (0 : ℂ) 1) hSu Φ B hB hΦ
    L L' C hL hLC I hI γ hγ fun τ hτ z hz => (hγB τ hτ z hz).1
  have h0' : w 0 = fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1)) := funext h0
  rw [← h0']
  refine contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary J O hJ f U hU hf hfinj hfimm
    K hK hKU htr I hI w (fun k => (hw k).1) (fun k => (hw k).2.1) (fun k => (hw k).2.2.1)
    (fun k => (hw k).2.2.2) ?_ ?_ ?_ n
  · intro p hp; rw [h0]; exact (hγB p.1 hp.1 p.2 hp.2).2
  · simpa only [h0] using hhol
  · simpa only [h0] using hbd

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {E F G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (Φ : ℂ × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ B))
    (L : ℂ → Y →L[ℝ] G) (L' : ℂ → Y →L[ℝ] (ℂ →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, fderivWithin ℝ (fun z => L z y) (closedBall 0 1) z = L' z y)
    (hLC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1, L z (γ τ) ∈ B ∧ Φ (z, L z (γ τ)) ∈ O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, L z (γ τ))))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, Φ (z, L z (γ τ)) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1))) (I ×ˢ closedBall 0 1) :=
  contDiffOn_family_of_isJHolomorphicOn_totallyReal_aux J O hJ f U hU hf hfinj hfimm K hK hKU htr Φ B hB hΦ L L' C hL hLC I hI γ hγ hγB hhol hbd n
