-- Prove2me | Theorems.hex_11.hex_61.Thm_GlobalTheory_T_quaternion_norm_one_prescribed_re_at_idempotent
-- name    : GlobalTheory.T.quaternion_norm_one_prescribed_re_at_idempotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:48:52.735206+00:00
-- url     : https://prove2.me/theorems/1161fd91-ca9e-53ad-b30f-595efd8ea2c0
-- title:
--   T: quaternion norm one prescribed re at idempotent
-- statement:
--   The T construction uses the quaternion norm one prescribed re at idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuaternionNormOnePrescribedReAtIdempotentStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuaternionNormOnePrescribedReAtIdempotentStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOnePrescribedReAtIdempotent
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOnePrescribedReAtIdempotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quaternion_norm_one_prescribed_re_at_idempotent : ∀ (R : Type) [CommRing R] (a b ε p q : R), ε * ε = ε → IsUnit a → IsUnit b → IsUnit (2 : R) → ε * (b - (p ^ 2 - a * q ^ 2)) = 0 → ∀ t : R, ∃ h : ℍ[R, a, b], nrm h = 1 ∧ ε * h.re = ε * t := by sorry
