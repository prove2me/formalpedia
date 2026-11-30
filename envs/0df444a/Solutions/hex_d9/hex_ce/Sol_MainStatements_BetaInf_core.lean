-- Prove2me | solution 1 for MainStatements.BetaInf.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:40.116866+00:00
-- url     : https://prove2.me/submissions/17bc0107-e924-4f11-975b-c18a6e54bd26

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
import Theorems.hex_4a.hex_ec.Thm_MainStatements_BetaInf_side_int
import Theorems.hex_e8.hex_b8.Thm_MainStatements_BetaInf_matrixCoefficient_rankOne_schur
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_70.hex_2a.Thm_Formalism_FourierDecayAlt_P_B6_ae_inSS
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_9c.hex_50.Thm_Formalism_FourierDecayAlt_P_conjugation_invariance_every_setting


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
theorem _root_.solution [CompleteSpace H] [CompleteSpace Wp] [CompleteSpace Wq] (D : B.RealPlaceData k r Wp Wq)
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)}
    (hσ : PI.UpqRep.IsDSHpk k r ε lam σ) (w0 : H) (a : Wp) (a' : Wq) (ha : a ≠ 0) (ha' : a' ≠ 0) (c d : ℝ)
    (hS : ∀ v w v' w' : H,
      ∫ x, ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ ∂D.μG = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ))
    (hbe : be D.z cStd D.π σ D.μW D.μN w0 w0 = (innerSL ℂ a).smulRight a)
    (hbe' : be D.z' cStd D.π' σ D.μW' D.μN w0 w0 = (innerSL ℂ a').smulRight a') :
    Integrable (fun p => B.xiTau D (1, 1) p * B.Ph D (rk1 c σ w0 a a') (rk1 c σ w0 a a') p) D.μSS ∧
      ∫ p, B.xiTau D (1, 1) p * B.Ph D (rk1 c σ w0 a a') (rk1 c σ w0 a a') p ∂D.μSS =
        ((c ^ 2 / d * (‖a‖ ^ 4 * ‖a'‖ ^ 4) : ℝ) : ℂ) := by
  have := P.B7.sf D.haarW
  have := P.B7.sf D.haarN
  have := P.B7.sf D.haarW'
  have hC := P.conjugation_invariance_every_setting k r Wp Wq D
  obtain ⟨i1, e1⟩ := side_int D.z_mem D.haarW D.haarN (fun h hh => hC h (Or.inl hh)) D.π σ w0 a ha hbe
  obtain ⟨i2, e2⟩ := side_int D.z'_mem D.haarW' D.haarN (fun h hh => hC h (Or.inr hh)) D.π' σ w0 a' ha' hbe'
  have i1' : Integrable (fun q => conj (sideF D.z D.π σ w0 a q)) (D.μW.prod D.μN) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp i1
  have hae : (fun p => B.xiTau D (1, 1) p * B.Ph D (rk1 c σ w0 a a') (rk1 c σ w0 a a') p) =ᵐ[D.μSS]
      fun p => (c : ℂ) ^ 2 / d * (conj (sideF D.z D.π σ w0 a p.1) * sideF D.z' D.π' σ w0 a' p.2) := by
    filter_upwards [P.B7.ae_inSS D] with p hp using matrixCoefficient_rankOne_schur D hσ w0 a a' c d hS p hp
  refine ⟨((i1'.mul_prod i2).const_mul _).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul]
  unfold B.RealPlaceData.μSS
  rw [integral_prod_mul (fun q => conj (sideF D.z D.π σ w0 a q)) (sideF D.z' D.π' σ w0 a'), integral_conj, e1, e2,
    Complex.conj_ofReal]
  push_cast
  ring
end MainStatements.BetaInf
