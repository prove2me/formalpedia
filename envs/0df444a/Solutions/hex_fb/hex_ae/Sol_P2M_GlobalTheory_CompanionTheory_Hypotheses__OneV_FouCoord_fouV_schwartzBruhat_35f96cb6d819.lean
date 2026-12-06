-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fouV_schwartzBruhat_35f96cb6d819
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:24:12.239929+00:00
-- url     : https://prove2.me/submissions/d7100bdd-c749-4e71-925b-99c493ad0ead

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_CompanionTheory_SW_CharDual_exists_eq_adelicChar_mul
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_fd.hex_a1.Thm_GlobalTheory_CompanionTheory_SW_TraceCoord_exists_trace_coord
import Theorems.hex_99.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fou_of_coord_5f51945b8b17
import Theorems.hex_5e.hex_c0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_isSchwartzBruhat_iff_bf07b0e3c729
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 2 < M →
    ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E),
    SdW F E σ M J (AF F) ψ 1 dx → ∀ Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ, IsSchwartzBruhat Φ →
    IsSchwartzBruhat (fouV σ J ψ dx Φ) ∧ ∀ z, fouV σ J ψ dx (fouV σ J ψ dx Φ) z = Φ (-z) := by
  intro F E _ _ _ _ _ σ hCM M J hJ _ ψ hψ dx hdx Φ hΦ
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let b := Module.finBasis F E
  obtain ⟨B, hsym, hdet, -, hR'⟩ := GlobalTheory.CompanionTheory.SW.TraceCoord.exists_trace_coord F E σ hCM M J hJ _ b
  obtain ⟨ξ, hξ, hψξ⟩ := GlobalTheory.CompanionTheory.SW.CharDual.exists_eq_adelicChar_mul ψ hψ
  obtain ⟨h1, -, -, -, -, -, -, hBor, -, -⟩ := GlobalTheory.CompanionTheory.SW.TopK.topTens_props F E σ hCM (AF F)
  haveI := h1
  haveI := hBor 1 M
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hdet
  have hNG : (ξ⁻¹ • B⁻¹) * (ξ • B) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hξ, one_smul,
      Matrix.nonsing_inv_mul B hu]
  have hGN : (ξ • B) * (ξ⁻¹ • B⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hξ, one_smul,
      Matrix.mul_nonsing_inv B hu]
  have hs : (ξ • B)ᵀ = ξ • B := by
    rw [Matrix.transpose_smul, hsym.eq]
  have hχ : ∀ X Y : Fin 1 → Fin M → AF F ⊗[F] E, ψ (BR (AF F) σ J X Y) =
      (adelicChar F (∑ i, crd (AF F) b M X i *
        ((ξ • B).map (algebraMap F (AF F)) *ᵥ crd (AF F) b M Y) i) : ℂ) := by
    intro X Y
    rw [hψξ]
    congr 2
    have e1 : (ξ • B).map (algebraMap F (AF F)) = algebraMap F (AF F) ξ • B.map (algebraMap F (AF F)) := by
      ext i j
      simp
    rw [e1, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hh : Algebra.trace (AF F) (AF F ⊗[F] E) (hR (AF F) σ J (X 0) (Y 0)) =
        crd (AF F) b M X ⬝ᵥ (B.map (algebraMap F (AF F)) *ᵥ crd (AF F) b M Y) := (hR' (AF F)).1 (X 0) (Y 0)
    rw [BR, Fin.sum_univ_one, hh, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hf := (isSchwartzBruhat_iff b Φ).1 hΦ
  obtain ⟨c1, c2⟩ := fou_of_coord (crd (AF F) b M) hNG hGN hs hχ dx hdx hf
  exact ⟨(isSchwartzBruhat_iff b _).2 c1, c2⟩
