-- Prove2me | Theorems.hex_31.hex_2b.Thm_GlobalTheory_T_levi_conjugation_haar
-- name    : GlobalTheory.T.levi_conjugation_haar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:09:17.678656+00:00
-- url     : https://prove2.me/theorems/312beff3-eed2-547f-b12a-106953b48c71
-- title:
--   T: levi conjugation haar
-- statement:
--   The T construction uses the levi conjugation haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjugationHaarStatement.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjugationHaarStatement.lean#L13-L19

import Mathlib
import Definitions.hex_d6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaar
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_79.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_conjugation_haar : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ (μN : Measure (unip σ G.V H)), μN.IsHaarMeasure →
    ∀ (l : (AE F E)ˣ) (g₀ : UA σ G₁.V.J) (h : UA σ G.V.J), IsLevi H l g₀ h →
    ∀ f : UA σ G.V.J → ℝ≥0∞, Measurable f →
      ∫⁻ n, f (h * n.1 * h⁻¹) ∂μN = ((absE F E l : ℝ≥0∞) ^ (b + 1))⁻¹ * ∫⁻ n, f n.1 ∂μN := by sorry
