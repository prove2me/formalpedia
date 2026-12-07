-- Prove2me | Theorems.hex_34.hex_d0.Thm_GlobalTheory_T_stabilizer_normalized_haar_restricted
-- name    : GlobalTheory.T.stabilizer_normalized_haar_restricted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:47:40.719267+00:00
-- url     : https://prove2.me/theorems/34d0a5d1-51ad-5e0f-b93d-db7f5bd1d8f0
-- title:
--   T: stabilizer normalized haar restricted
-- statement:
--   The T construction uses the stabilizer normalized haar restricted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerNormalizedHaarRestrictedStatement.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerNormalizedHaarRestrictedStatement.lean#L15-L27

import Mathlib
import Definitions.hex_21.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerNormalizedHaarRestricted
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_78.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerNormalizedHaarRestrictedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stabilizer_normalized_haar_restricted : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n r s : ℕ} {X : Spc F E n}, B.IsGood σ → X.IsHerm σ B r s →
    ∀ {K : Subgroup (UA σ X.J)}, IsStab B K →
    ∀ (μK : Measure K), μK.IsHaarMeasure →
    ∀ (μKI : Measure (KAt K (evI F))), IsNormK K (evI F) μKI →
    ∀ (μKv : ∀ v : Pl F, Measure (KAt K (evFin F v))), (∀ v, IsNormK K (evFin F v) (μKv v)) →
    ∃ κK : ℝ, 0 < κK ∧ ∀ (T : Finset (Pl F)) (a : UA σ X.J → ℂ) (b : Pl F → UA σ X.J → ℂ),
      Integrable (fun k : KAt K (evI F) => a k.1) μKI →
      (∀ v ∈ T, Integrable (fun k : KAt K (evFin F v) => b v k.1) (μKv v)) →
      Integrable (fun k : K => a (compArch σ X.J k.1) * ∏ v ∈ T, b v (compAt σ X.J v k.1)) μK ∧
      ∫ k : K, a (compArch σ X.J k.1) * ∏ v ∈ T, b v (compAt σ X.J v k.1) ∂μK =
        κK * (∫ k : KAt K (evI F), a k.1 ∂μKI) * ∏ v ∈ T, ∫ k : KAt K (evFin F v), b v k.1 ∂(μKv v) := by sorry
