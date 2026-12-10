-- Prove2me | Theorems.hex_1f.hex_7f.Thm_GlobalTheory_EisMidConv_lintegral_midSet_lt_top
-- name    : GlobalTheory.EisMidConv.lintegral_midSet_lt_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:36:39.946391+00:00
-- url     : https://prove2.me/theorems/1f7f2d83-83aa-566e-afef-da46e3d6f840
-- title:
--   Eis Mid Conv: lintegral mid Set lt top
-- statement:
--   The Eis Mid Conv construction uses the lintegral mid Set lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHaarIntegralConstant.lean#L12-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHaarIntegralConstant.lean#L12-L43

import Mathlib
import Definitions.hex_af.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslateStatement
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinTransverseTermFormulaStatement
import Definitions.hex_36.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactRightTranslateStatement
import Definitions.hex_85.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesConvergesRightHalfStatement
import Definitions.hex_be.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHaarIntegralConstant
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisMidConv

theorem GlobalTheory.EisMidConv.lintegral_midSet_lt_top : GlobalTheory.Published.EisensteinIsotropicLine → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
    ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T → ∀ (μ : Measure (unipRad σ J (col0 X))) (𝓕 : Set (unipRad σ J (col0 X))), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratPts σ J).subgroupOf (unipRad σ J (col0 X))) 𝓕 μ → μ 𝓕 = 1 →
    ∀ s : ℝ, (n : ℝ) - 2 < s → ∀ g : GAd σ J,
    ∫⁻ u in 𝓕, ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T, ENNReal.ofReal (h (t.1.1 * (u.1 * g)) ^ s) ∂μ < ⊤ := by sorry
