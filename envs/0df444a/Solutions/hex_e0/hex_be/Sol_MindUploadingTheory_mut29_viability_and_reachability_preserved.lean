-- Prove2me | solution 1 for MindUploadingTheory.mut29_viability_and_reachability_preserved
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T06:18:56.36466+00:00
-- url     : https://prove2.me/submissions/51efdc99-1818-49b1-85e8-aab4b7b087a2

import Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
open scoped BigOperators
open Set Filter MindUploadingTheory

theorem solution {E F U V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace U] [TopologicalSpace V]
    (f : E → U → E) (g : F → V → F)
    (ψ : E ≃ₜ F) (ρ : U ≃ₜ V)
    (Dψ : E → E →L[ℝ] F) (Dinv : F → F →L[ℝ] E)
    (hψ : ∀ b, HasFDerivAt (fun x => ψ x) (Dψ b) b)
    (hinv : ∀ b, HasFDerivAt (fun x => ψ.symm x) (Dinv b) b)
    (hfield : ∀ b u, Dψ b (f b u) = g (ψ b) (ρ u))
    [Nonempty U] (hwell : MUT_ControlWellPosed f) (K G : Set E) :
    MUT_ControlWellPosed g ∧
    MUT_ViabilityKernel g (ψ '' K) = ψ '' MUT_ViabilityKernel f K ∧
    (∀ T : ℝ, MUT_ReachAt g (ψ '' G) T = ψ '' MUT_ReachAt f G T) ∧
    MUT_ReachableInitial g (ψ '' G) = ψ '' MUT_ReachableInitial f G := by
  -- left inverse of the derivative
  have hleft : ∀ b, (Dinv (ψ b)).comp (Dψ b) = ContinuousLinearMap.id ℝ E := by
    intro b
    have h1 : HasFDerivAt (fun x => ψ.symm (ψ x)) ((Dinv (ψ b)).comp (Dψ b)) b :=
      (hinv (ψ b)).comp b (hψ b)
    have h2 : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℝ E) b := hasFDerivAt_id b
    have h3 : (fun x => ψ.symm (ψ x)) = fun x : E => x := funext fun x => by simp
    rw [h3] at h1
    exact h1.unique h2
  have fwd : ∀ (S : Set ℝ) (u : ℝ → U) (x : ℝ → E), MUT_ControlPathOn f u x S →
      MUT_ControlPathOn g (fun t => ρ (u t)) (fun t => ψ (x t)) S := by
    rintro S u x ⟨hu, hx, hd⟩
    refine ⟨ρ.continuous.comp_continuousOn hu, ψ.continuous.comp_continuousOn hx, fun t ht => ?_⟩
    have := (hψ (x t)).comp_hasDerivWithinAt t (hd t ht)
    rw [hfield] at this
    exact this
  have bwd : ∀ (S : Set ℝ) (v : ℝ → V) (y : ℝ → F), MUT_ControlPathOn g v y S →
      MUT_ControlPathOn f (fun t => ρ.symm (v t)) (fun t => ψ.symm (y t)) S := by
    rintro S v y ⟨hv, hy, hd⟩
    refine ⟨ρ.symm.continuous.comp_continuousOn hv, ψ.symm.continuous.comp_continuousOn hy,
      fun t ht => ?_⟩
    have h := (hinv (y t)).comp_hasDerivWithinAt t (hd t ht)
    have key : Dinv (y t) (g (y t) (v t)) = f (ψ.symm (y t)) (ρ.symm (v t)) := by
      have e := hfield (ψ.symm (y t)) (ρ.symm (v t))
      simp only [Homeomorph.apply_symm_apply] at e
      rw [← e]
      have := congrArg (fun L => L (f (ψ.symm (y t)) (ρ.symm (v t)))) (hleft (ψ.symm (y t)))
      simpa using this
    rw [key] at h
    exact h
  have hR : ∀ T : ℝ, MUT_ReachAt g (ψ '' G) T = ψ '' MUT_ReachAt f G T := by
    intro T
    ext b'
    constructor
    · rintro ⟨hT, v, y, hy0, hpy, hyG⟩
      refine ⟨ψ.symm b', ⟨hT, fun t => ρ.symm (v t), fun t => ψ.symm (y t), by simp [hy0],
        bwd _ _ _ hpy, ?_⟩, by simp⟩
      obtain ⟨k, hk, hky⟩ := hyG
      simp [← hky, hk]
    · rintro ⟨b, ⟨hT, u, x, hx0, hpx, hxG⟩, rfl⟩
      exact ⟨hT, fun t => ρ (u t), fun t => ψ (x t), by simp [hx0], fwd _ _ _ hpx, ⟨x T, hxG, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv b'
    have hu : ContinuousOn (fun t => ρ.symm (v t)) (Ici 0) :=
      ρ.symm.continuous.comp_continuousOn hv
    obtain ⟨x, hx0, hpath, huniq⟩ := hwell _ hu (ψ.symm b')
    refine ⟨fun t => ψ (x t), by simp [hx0], ?_, ?_⟩
    · have := fwd _ _ _ hpath
      simpa using this
    · intro y hy0 hpy t ht
      have := huniq (fun t => ψ.symm (y t)) (by simp [hy0]) (bwd _ _ _ hpy) t ht
      show y t = ψ (x t)
      rw [← this]; simp
  · ext b'
    constructor
    · rintro ⟨v, y, hy0, hpy, hyK⟩
      refine ⟨ψ.symm b', ⟨fun t => ρ.symm (v t), fun t => ψ.symm (y t), by simp [hy0],
        bwd _ _ _ hpy, fun t ht => ?_⟩, by simp⟩
      obtain ⟨k, hk, hky⟩ := hyK t ht
      simp [← hky, hk]
    · rintro ⟨b, ⟨u, x, hx0, hpx, hxK⟩, rfl⟩
      refine ⟨fun t => ρ (u t), fun t => ψ (x t), by simp [hx0], fwd _ _ _ hpx, fun t ht => ?_⟩
      exact ⟨x t, hxK t ht, rfl⟩
  · exact hR
  · ext b'
    constructor
    · rintro ⟨T, hT⟩
      rw [hR T] at hT
      obtain ⟨b, hb, rfl⟩ := hT
      exact ⟨b, ⟨T, hb⟩, rfl⟩
    · rintro ⟨b, ⟨T, hb⟩, rfl⟩
      exact ⟨T, by rw [hR T]; exact ⟨b, hb, rfl⟩⟩
