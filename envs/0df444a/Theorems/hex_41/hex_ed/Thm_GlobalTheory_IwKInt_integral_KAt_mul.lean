-- Prove2me | Theorems.hex_41.hex_ed.Thm_GlobalTheory_IwKInt_integral_KAt_mul
-- name    : GlobalTheory.IwKInt.integral_KAt_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:37:13.021715+00:00
-- url     : https://prove2.me/theorems/41edcba9-e873-5954-b96a-bc347bd2e7d2
-- title:
--   Iw KInt: integral KAt mul
-- statement:
--   The Iw KInt construction uses the integral KAt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseB.lean#L252-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseB.lean#L252-L296

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_3f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHaarMeasureNormal
import Definitions.hex_6d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicative
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarModulusStatement
import Definitions.hex_1f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIff
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComponents
import Definitions.hex_d3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IwKInt
open GlobalTheory.ThK.ConeEuler GlobalTheory.IwLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {b : ℕ} {X : Spc F E (b + 2)} {X₁ : Spc F E b} {r s r₁ s₁ i₀ i₁ : ℕ} {H : Plane E (b + 2) b}

theorem GlobalTheory.IwKInt.integral_KAt_mul (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hX₁ : X₁.IsHerm σ B r₁ s₁)
    (hH : H.IsAdapted σ B X X₁ i₀ i₁) {K : Subgroup (UA σ X.J)} (hK : IsStab B K) (v : Pl F)
    (μK : Measure (KAt K (evFin F v))) [μK.IsHaarMeasure] (f : UA σ X.J → ℂ)
    (hsm : ∃ U ∈ 𝓝 (1 : UA σ X.J), ∀ g ∈ UAt σ X (evFin F v), ∀ x ∈ U, x ∈ UAt σ X (evFin F v) → f (g * x) = f g)
    (hu : ∀ u ∈ unip σ X H, u ∈ UAt σ X (evFin F v) → ∀ g ∈ UAt σ X (evFin F v), f (u * g) = f g)
    (hlev : ∀ t g₀ m, IsLevi H t g₀ m → m ∈ UAt σ X (evFin F v) → g₀ ∈ UAt σ X₁ (evFin F v) →
      ∀ g ∈ UAt σ X (evFin F v), f (m * g) = ((absE F E t : ℝ) : ℂ) ^ (b + 1) * f g)
    {g : UA σ X.J} (hg : g ∈ UAt σ X (evFin F v)) : ∫ k, f (k.1 * g) ∂μK = ∫ k, f k.1 ∂μK := by sorry
