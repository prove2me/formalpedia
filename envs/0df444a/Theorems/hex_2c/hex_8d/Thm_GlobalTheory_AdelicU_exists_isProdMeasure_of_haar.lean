-- Prove2me | Theorems.hex_2c.hex_8d.Thm_GlobalTheory_AdelicU_exists_isProdMeasure_of_haar
-- name    : GlobalTheory.AdelicU.exists_isProdMeasure_of_haar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:06:58.67828+00:00
-- url     : https://prove2.me/theorems/2c8d25e5-321a-5ca2-b063-24ac4e0b7269
-- title:
--   Adelic U: exists is Prod Measure of haar
-- statement:
--   The Adelic U construction uses the exists is Prod Measure of haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUniqueIsProdMeasureFinAway.lean#L394-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUniqueIsProdMeasureFinAway.lean#L394-L402

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
variable [Submodule.IsLattice E L]
variable {σ J L}
variable (L)

theorem GlobalTheory.AdelicU.exists_isProdMeasure_of_haar (μ : Measure (GAd σ J)) [μ.IsHaarMeasure] :
    ∃ μi : ∀ w, Measure (GArch σ J w), IsProdMeasure σ J L μi (haarLoc σ J L) μ := by sorry
