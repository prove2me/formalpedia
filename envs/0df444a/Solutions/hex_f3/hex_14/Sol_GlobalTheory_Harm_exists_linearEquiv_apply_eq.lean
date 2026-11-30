-- Prove2me | solution 1 for GlobalTheory.Harm.exists_linearEquiv_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:07:26.353837+00:00
-- url     : https://prove2.me/submissions/23f7e056-a615-456e-afae-d1d720732fc8

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]
namespace GlobalTheory.Harm
theorem _root_.solution [FiniteDimensional K V] [FiniteDimensional K V']
    (hd : finrank K V = finrank K V') {v : ι → V} {w : ι → V'} (hv : LinearIndependent K v)
    (hw : LinearIndependent K w) : ∃ e : V ≃ₗ[K] V', ∀ i, e (v i) = w i := by
  let e₀ : V ≃ₗ[K] V' := LinearEquiv.ofFinrankEq V V' hd
  have hw' : LinearIndependent K (e₀.symm ∘ w) := hw.map' e₀.symm.toLinearMap e₀.symm.ker
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Basis.span hv).equiv (Basis.span hw') (Equiv.refl ι))
  refine ⟨g.trans e₀, fun i => ?_⟩
  have := hg (Basis.span hv i)
  rw [Basis.equiv_apply, Basis.span_apply, Basis.span_apply] at this
  simp [← this]
end GlobalTheory.Harm
