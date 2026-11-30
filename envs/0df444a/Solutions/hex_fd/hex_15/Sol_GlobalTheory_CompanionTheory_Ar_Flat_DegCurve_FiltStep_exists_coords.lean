-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:32:14.720929+00:00
-- url     : https://prove2.me/submissions/1c7ee836-1224-4b2e-b4ef-eb38dd555aac

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
import Theorems.hex_a5.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_apply_mem_idealV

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
theorem _root_.solution (τ : A →+* Module.End K V) {r : ℕ} (x : Fin r → V) (χ : A →ₐ[k] k)
    (hc : ∀ (c : k) (y : V), τ (algebraMap k A c) y = algebraMap k K c • y)
    (hspan : ∀ y : V, y ∈ Submodule.span K (Set.range fun q : A × Fin r => τ q.1 (x q.2)))
    (v : V) : ∃ d : Fin r → K, v - ∑ s, d s • x s ∈ idealV τ (RingHom.ker χ) := by
  have h : Submodule.span K (Set.range fun q : A × Fin r => τ q.1 (x q.2)) ≤
      Submodule.span K (Set.range x) ⊔ idealV τ (RingHom.ker χ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, s⟩, rfl⟩
    have ha : a - algebraMap k A (χ a) ∈ RingHom.ker χ := by
      simp [RingHom.mem_ker]
    have e : τ a (x s) = algebraMap k K (χ a) • x s + τ (a - algebraMap k A (χ a)) (x s) := by
      rw [map_sub, LinearMap.sub_apply, hc]
      abel
    show τ a (x s) ∈ _
    rw [e]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)) (apply_mem_idealV τ ha _)
  obtain ⟨p, hp, μ, hμ, e⟩ := Submodule.mem_sup.1 (h (hspan v))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hp
  refine ⟨d, ?_⟩
  rw [hd, ← e, add_sub_cancel_left]
  exact hμ
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
