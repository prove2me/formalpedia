-- Prove2me | Theorems.hex_30.hex_6b.Thm_P2M_GlobalTheory_Ker_Mean_dblz__shift_16cc4f9db93b
-- name    : P2M_GlobalTheory_Ker_Mean_dblz__shift_16cc4f9db93b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:20:23.936157+00:00
-- url     : https://prove2.me/theorems/306b08b9-863c-5c12-a4d1-41b04703e8e8
-- title:
--   P2 M Global Theory Ker Mean dblz  shift 16cc4f9db93b: P2 M Global Theory Ker Mean dblz  shift 16cc4f9db93b
-- statement:
--   The P2 M Global Theory Ker Mean dblz  shift 16cc4f9db93b construction uses the P2 M Global Theory Ker Mean dblz  shift 16cc4f9db93b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MeanRealTorusNormalisedThetaMulConj.lean#L92-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MeanRealTorusNormalisedThetaMulConj.lean#L92-L115

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_e4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFn
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledGaussianKernelDiagonalTranslationInvarianStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical Pointwise
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Mean
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (X : Data E r)
  (idx : Fin g ≃ X.Ψ × Fin r) {n : ℕ}

theorem P2M_GlobalTheory_Ker_Mean_dblz__shift_16cc4f9db93b (x₁ x₂ : Frame X.Ψ r) (τ : X.Ψ) (h : (aLin X x₁ x₂ τ).det ≠ 0)
    (a b w : WR X n) (k : Fin n) :
    dblz' X idx x₁ x₂ (zR X idx x₁ (w + a)) (fun k i => conj (zR X idx x₂ (w + b) k i)) τ k =
      dblz' X idx x₁ x₂ (zR X idx x₁ a) (fun k i => conj (zR X idx x₂ b k i)) τ k +
        (τ.1 X.κ0 / 2) • (w τ k ᵥ* X.Gm.map τ.1) := by sorry

alias «GlobalTheory».«Ker».«Mean».«dblz'_shift» := P2M_GlobalTheory_Ker_Mean_dblz__shift_16cc4f9db93b
