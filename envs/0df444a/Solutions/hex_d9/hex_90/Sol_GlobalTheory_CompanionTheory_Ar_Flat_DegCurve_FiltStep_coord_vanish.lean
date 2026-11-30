-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.coord_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:31.159554+00:00
-- url     : https://prove2.me/submissions/839959fb-e176-4506-98c5-19a829e255f9

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
import Theorems.hex_83.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_idealV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K A V k : Type} [Field K] [CommRing A] [AddCommGroup V] [Module K V] [Field k]
  [Algebra k K] [Algebra k A]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
theorem _root_.solution (τ : A →+* Module.End K V) {r : ℕ} (x : Fin r → V) (Θ : Fin r → V →ₗ[K] K)
    (l : A →ₗ[k] k)
    (hΘ : ∀ s s' a, Θ s (τ a (x s')) = if s = s' then algebraMap k K (l a) else 0)
    (hspan : ∀ y : V, y ∈ Submodule.span K (Set.range fun q : A × Fin r => τ q.1 (x q.2)))
    {U : Ideal A} (hl : ∀ a ∈ U, l a = 0) (s : Fin r) {y : V} (hy : y ∈ idealV τ U) :
    Θ s y = 0 := by
  have : idealV τ U ≤ LinearMap.ker (Θ s) := idealV_le τ fun u hu v => by
    have h : Submodule.span K (Set.range fun q : A × Fin r => τ q.1 (x q.2)) ≤
        (LinearMap.ker (Θ s)).comap (τ u) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨a, s'⟩, rfl⟩
      show Θ s (τ u (τ a (x s'))) = 0
      rw [← Module.End.mul_apply, ← map_mul, hΘ, hl _ (U.mul_mem_right a hu)]
      simp
    exact h (hspan v)
  exact this hy
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
