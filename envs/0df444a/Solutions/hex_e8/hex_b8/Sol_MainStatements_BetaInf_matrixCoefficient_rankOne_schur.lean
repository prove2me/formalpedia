-- Prove2me | solution 1 for MainStatements.BetaInf.matrixCoefficient_rankOne_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:35:09.251573+00:00
-- url     : https://prove2.me/submissions/87f5e9de-41df-42eb-b3cd-147d23916e66

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
import Theorems.hex_12.hex_b2.Thm_MainStatements_BetaInf_hsInner_rankOne
import Theorems.hex_00.hex_98.Thm_MainStatements_BetaInf_xi_one
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_b0.hex_fb.Thm_Formalism_FourierDecayAlt_P_B7_ae_mem
import Theorems.hex_23.hex_d9.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_uh_mul
import Theorems.hex_67.hex_3c.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_sigma_inner
import Theorems.hex_2e.hex_86.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uh_inv
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_a8.hex_4c.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_sigma_mul
import Theorems.hex_bc.hex_50.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_uh_mul
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace MainStatements.BetaInf
theorem _root_.solution [CompleteSpace H] (D : B.RealPlaceData k r Wp Wq) {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)} (hσ : PI.UpqRep.IsDSHpk k r ε lam σ) (w0 : H)
    (a : Wp) (a' : Wq) (c d : ℝ)
    (hS : ∀ v w v' w' : H,
      ∫ x, ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ ∂D.μG = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ))
    (p : B.SS k r) (hp : D.inSS p) :
    B.xiTau D (1, 1) p * B.Ph D (rk1 c σ w0 a a') (rk1 c σ w0 a a') p =
      (c : ℂ) ^ 2 / d * (conj (sideF D.z D.π σ w0 a p.1) * sideF D.z' D.π' σ w0 a' p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  set s : Mx k r := Matrix.of p.1.2 * Matrix.of p.1.1 with hs
  set s' : Mx k r := Matrix.of p.2.2 * Matrix.of p.2.1 with hs'
  have hsG : s ∈ UH (Hpk k r) := P.DDSmoothness.uh_mul h2.1 h1.1
  have hsG' : s' ∈ UH (Hpk k r) := P.DDSmoothness.uh_mul h4.1 h3.1
  obtain ⟨hsi, hss, hss2⟩ := P.MatrixMultiplicationContinuity.uh_inv hsG
  have hsii : s⁻¹⁻¹ = s := Matrix.inv_eq_right_inv hss2
  have hPh : B.Ph D (rk1 c σ w0 a a') (rk1 c σ w0 a a') p =
      (c : ℂ) ^ 2 * (⟪a, D.π (Matrix.of p.1.1) a⟫_ℂ * ⟪a', D.π' (Matrix.of p.2.1)⁻¹ a'⟫_ℂ) *
        (⟪w0, σ s' w0⟫_ℂ * ⟪σ s w0, w0⟫_ℂ / (d : ℂ)) := by
    unfold B.Ph
    rw [← hS, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [P.B7.ae_mem D.haarG] with g hg
    have e : B.sgs p (Matrix.of g) = s⁻¹ * (Matrix.of g * s') := by
      unfold B.sgs
      rw [hs, hs', Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
    have e2 : ⟪w0, σ (B.sgs p (Matrix.of g)) w0⟫_ℂ = ⟪σ s w0, σ (Matrix.of g) (σ s' w0)⟫_ℂ := by
      rw [e, P.TranslationBesselVanishing.sigma_mul hσ hsi (P.DDSmoothness.uh_mul hg hsG'), P.TranslationBesselVanishing.sigma_mul hσ hg hsG',
        ContinuousLinearMap.comp_apply, P.MatrixMultiplicationContinuity.sigma_inner hσ hsi, hsii]
      rfl
    unfold B.rho rk1
    rw [hsInner_rankOne, e2]
    ring
  have hπ : conj ⟪a, D.π (Matrix.of p.1.1)⁻¹ a⟫_ℂ = ⟪a, D.π (Matrix.of p.1.1) a⟫_ℂ := by
    obtain ⟨hi, hhi, -⟩ := P.MatrixMultiplicationContinuity.uw_inv h1
    have hiso : ∀ x y, ⟪D.π (Matrix.of p.1.1) x, D.π (Matrix.of p.1.1) y⟫_ℂ = ⟪x, y⟫_ℂ :=
      (LinearMap.norm_map_iff_inner_map_map ((D.π (Matrix.of p.1.1) : Wp →L[ℂ] Wp) : Wp →ₗ[ℂ] Wp)).1
        (D.π_unitary _ h1)
    have e : D.π (Matrix.of p.1.1) (D.π (Matrix.of p.1.1)⁻¹ a) = a := by
      have := congrArg (fun T : Wp →L[ℂ] Wp => T a) (D.π_rep.2 _ h1 _ hi)
      simp only [hhi, D.π_rep.1] at this
      exact this.symm
    rw [inner_conj_symm, ← hiso, e]
  rw [hPh, xi_one]
  unfold sideF
  rw [map_mul, map_mul, hπ, inner_conj_symm, ← hs, ← hs', Complex.star_def, Complex.conj_conj]
  ring
end MainStatements.BetaInf
