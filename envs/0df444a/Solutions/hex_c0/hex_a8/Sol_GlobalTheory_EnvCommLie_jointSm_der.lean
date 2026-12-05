-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.jointSm_der
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:17.051163+00:00
-- url     : https://prove2.me/submissions/90b943d4-58a5-4059-b027-530a4f8255cd

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_3a.hex_4e.Thm_GlobalTheory_EnvCommLie_contDiff_deriv_param
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_EnvCommLie_unit_mul
import Theorems.hex_92.hex_b4.Thm_GlobalTheory_SmoothForms_DerLinear_contDiff_exp
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_SmoothForms_DerLinear_exp_unitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}
theorem solution (H : IsLieData σ j s) (Y : L) {Ψ : ℝ → G → ℂ} (hΨ : JointSm σ s Ψ) :
    JointSm σ s (fun t => Der (expMap j s) Y (Ψ t)) := by
  intro g P _ _ c hc hu
  have hc' : ContDiff ℝ ∞ fun p : P × ℝ => c p.1 * NormedSpace.exp (j (p.2 • Y)) :=
    (hc.comp contDiff_fst).mul ((DerLinear.contDiff_exp H).comp (contDiff_snd.smul contDiff_const))
  have hF := hΨ g (P × ℝ) _ hc' (fun p => unit_mul H (hu p.1) (DerLinear.exp_unitary H _))
  have hK : ContDiff ℝ ∞ fun q : (ℝ × P) × ℝ =>
      Ψ q.1.1 (g * s (c q.1.2 * NormedSpace.exp (j (q.2 • Y)))) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  convert contDiff_deriv_param hK using 1
  funext q
  simp only [Der, expMap]
  congr 1
  funext r
  rw [mul_assoc, H.mul _ _ (hu _) (DerLinear.exp_unitary H _)]
