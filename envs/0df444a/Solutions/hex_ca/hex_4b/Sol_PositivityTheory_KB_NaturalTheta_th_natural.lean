-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.th_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:27:20.511404+00:00
-- url     : https://prove2.me/submissions/380d11bb-5c47-40de-b6a1-dc7f6c77046c

import Mathlib
import Definitions.hex_66.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ThEqZeroIff
import Theorems.hex_ca.hex_e2.Thm_PositivityTheory_KB_NaturalTheta_th_jz
import Theorems.hex_34.hex_78.Thm_PositivityTheory_KB_NaturalTheta_exists_jz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable {C1 C0 H V1 V0 C1' C0' H' V1' V0' : Type} [AddCommGroup C1] [AddCommGroup C0]
  [AddCommGroup H] [AddCommGroup V1] [AddCommGroup V0] [Module ℝ V1] [Module ℝ V0]
  [AddCommGroup C1'] [AddCommGroup C0'] [AddCommGroup H'] [AddCommGroup V1'] [AddCommGroup V0']
  [Module ℤ H] [Module ℤ H']
  [Module ℝ V1'] [Module ℝ V0']
  (d0 : C1 →ₗ[ℤ] C0) (p : LinearMap.ker d0 →ₗ[ℤ] H)
  (e1 : ℝ ⊗[ℤ] C1 ≃ₗ[ℝ] V1) (e0 : ℝ ⊗[ℤ] C0 ≃ₗ[ℝ] V0) (D0 : V1 →ₗ[ℝ] V0)
  (d0' : C1' →ₗ[ℤ] C0') (p' : LinearMap.ker d0' →ₗ[ℤ] H')
  (e1' : ℝ ⊗[ℤ] C1' ≃ₗ[ℝ] V1') (e0' : ℝ ⊗[ℤ] C0' ≃ₗ[ℝ] V0') (D0' : V1' →ₗ[ℝ] V0')
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution (h0 : D0 ∘ₗ e1.toLinearMap = e0.toLinearMap ∘ₗ d0.baseChange ℝ)
    (h0' : D0' ∘ₗ e1'.toLinearMap = e0'.toLinearMap ∘ₗ d0'.baseChange ℝ)
    (c1 : C1 →ₗ[ℤ] C1') (q : H →ₗ[ℤ] H') (F : V1 →ₗ[ℝ] V1')
    (hF : F ∘ₗ e1.toLinearMap = e1'.toLinearMap ∘ₗ c1.baseChange ℝ)
    (hc : ∀ x ∈ LinearMap.ker d0, c1 x ∈ LinearMap.ker d0')
    (hq : ∀ x : LinearMap.ker d0, p' ⟨c1 x, hc x x.2⟩ = q (p x))
    (z : LinearMap.ker D0) (z' : LinearMap.ker D0') (hz : z'.1 = F z.1) :
    th d0' p' e1' e0' D0' h0' z' = q.baseChange ℝ (th d0 p e1 e0 D0 h0 z) := by
  obtain ⟨zv, hzv⟩ := z
  obtain ⟨w, hw⟩ := exists_jz d0 e1 e0 D0 h0 ⟨zv, hzv⟩
  simp only at hw
  subst hw
  obtain ⟨zv', hzv'⟩ := z'
  simp only at hz
  subst hz
  rw [th_jz d0 p e1 e0 D0 h0 w hzv]
  have hcomp : c1 ∘ₗ (LinearMap.ker d0).subtype
      = (LinearMap.ker d0').subtype ∘ₗ c1.restrict hc := LinearMap.ext fun x => rfl
  have hj : F (jz d0 e1 w) = jz d0' e1' ((c1.restrict hc).baseChange ℝ w) := by
    simp only [jz, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have := LinearMap.congr_fun hF ((LinearMap.ker d0).subtype.baseChange ℝ w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, ← LinearMap.comp_apply (c1.baseChange ℝ), ← LinearMap.baseChange_comp, hcomp,
      LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hmem : jz d0' e1' ((c1.restrict hc).baseChange ℝ w) ∈ LinearMap.ker D0' := hj ▸ hzv'
  have heq : (⟨F (jz d0 e1 w), hzv'⟩ : LinearMap.ker D0')
      = ⟨jz d0' e1' ((c1.restrict hc).baseChange ℝ w), hmem⟩ := Subtype.ext hj
  rw [heq, th_jz d0' p' e1' e0' D0' h0' _ hmem, ← LinearMap.comp_apply (p'.baseChange ℝ),
    ← LinearMap.baseChange_comp, ← LinearMap.comp_apply (q.baseChange ℝ),
    ← LinearMap.baseChange_comp]
  rw [show p' ∘ₗ c1.restrict hc = q ∘ₗ p from LinearMap.ext fun x => hq x]
end PositivityTheory.KB.NaturalTheta
