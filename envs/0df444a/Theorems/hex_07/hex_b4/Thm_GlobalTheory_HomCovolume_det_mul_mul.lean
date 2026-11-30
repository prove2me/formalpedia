-- Prove2me | Theorems.hex_07.hex_b4.Thm_GlobalTheory_HomCovolume_det_mul_mul
-- name    : GlobalTheory.HomCovolume.det_mul_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:01:47.527292+00:00
-- url     : https://prove2.me/theorems/07b4c7fc-7a97-5da0-a06f-1789ddd8d9b9
-- title:
--   Hom Covolume: det mul mul
-- statement:
--   The Hom Covolume construction uses the det mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L165-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L165-L187

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume

theorem GlobalTheory.HomCovolume.det_mul_mul {r s : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin s) (Fin s) ℂ)
    (f : (Fin r → Fin s → ℂ) →ₗ[ℂ] (Fin r → Fin s → ℂ))
    (hf : ∀ T, Matrix.of (f T) = A * Matrix.of T * B) : LinearMap.det f = A.det ^ s * B.det ^ r := by sorry
