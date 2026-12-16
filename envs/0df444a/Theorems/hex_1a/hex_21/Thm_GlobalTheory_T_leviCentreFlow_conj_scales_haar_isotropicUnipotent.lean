-- Prove2me | Theorems.hex_1a.hex_21.Thm_GlobalTheory_T_leviCentreFlow_conj_scales_haar_isotropicUnipotent
-- name    : GlobalTheory.T.leviCentreFlow_conj_scales_haar_isotropicUnipotent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:20:14.416619+00:00
-- url     : https://prove2.me/theorems/1a21abe6-813d-5e82-8454-6c64f7a1b641
-- title:
--   T: levi Centre Flow conj scales haar isotropic Unipotent
-- statement:
--   The T construction uses the levi Centre Flow conj scales haar isotropic Unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCentreFlowConjScalesHaarIsotropicUnipotentStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCentreFlowConjScalesHaarIsotropicUnipotentStatement.lean#L8-L9

import Mathlib
import Definitions.hex_94.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCentreFlowConjScalesHaarIsotropicUnipotent
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCentreFlowConjScalesHaarIsotropicUnipotentStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.leviCentreFlow_conj_scales_haar_isotropicUnipotent : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ b, IsFlowJ σ J X Y b → ∀ ν : Measure (unipRad σ J X), ν.IsHaarMeasure → ∀ (t : ℝ) (f : GAd σ J → ℝ≥0∞), Measurable f → ∫⁻ u : unipRad σ J X, f (b t * u * (b t)⁻¹) ∂ν = ENNReal.ofReal (Real.exp (-(((n : ℝ) - (r + 1)) * t))) * ∫⁻ u : unipRad σ J X, f u ∂ν := by sorry
