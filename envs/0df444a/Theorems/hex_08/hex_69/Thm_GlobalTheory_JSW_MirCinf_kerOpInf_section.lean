-- Prove2me | Theorems.hex_08.hex_69.Thm_GlobalTheory_JSW_MirCinf_kerOpInf_section
-- name    : GlobalTheory.JSW.MirCinf.kerOpInf_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:56:35.280198+00:00
-- url     : https://prove2.me/theorems/0869061d-6505-5d75-a16d-ab9395957423
-- title:
--   Mir Cinf: ker Op Inf section
-- statement:
--   The Mir Cinf construction uses the ker Op Inf section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOperatorGLnSmoothAffineTranslationSection.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOperatorGLnSmoothAffineTranslationSection.lean#L17-L45

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharactersStatement
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMatrixSmoothingModerateGrowthStatement
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralBoundSmoothStatement
import Definitions.hex_ce.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanRapidKernelOperatorCompRapidFamilyStatement
import Definitions.hex_23.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingAffineFamilyEqIntegralKernelStatement
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf

theorem GlobalTheory.JSW.MirCinf.kerOpInf_section : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (σ₀ : Fin n → Fin n → Cinf E) (L : Z →L[ℝ] (Fin n → Fin n → Cinf E)) (χ : Z → ℂ) (α : (Fin n → Fin n → Cinf E) → ℂ), ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ z ∈ tsupport χ, IsUnit (Matrix.of (σ₀ + L z))) → ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ {x | IsUnit (Matrix.of x)} → ∀ T : (GL (Fin n) (Cinf E) → ℂ) → Z → GL (Fin n) (Cinf E) → ℂ, IsKerOpInf T → IsKerOpInf (fun W z g => χ z * T (smoothMatInf α W) z (g * (toGLInf (Matrix.of (σ₀ + L z)))⁻¹)) := by sorry
