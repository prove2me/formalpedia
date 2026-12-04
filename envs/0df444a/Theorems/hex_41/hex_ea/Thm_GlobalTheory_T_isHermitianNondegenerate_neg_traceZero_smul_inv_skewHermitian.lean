-- Prove2me | Theorems.hex_41.hex_ea.Thm_GlobalTheory_T_isHermitianNondegenerate_neg_traceZero_smul_inv_skewHermitian
-- name    : GlobalTheory.T.isHermitianNondegenerate_neg_traceZero_smul_inv_skewHermitian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:46:14.798009+00:00
-- url     : https://prove2.me/theorems/41ea020e-fa84-5b92-87c9-69bf1e70ab93
-- title:
--   T: is Hermitian Nondegenerate neg trace Zero smul inv skew Hermitian
-- statement:
--   The T construction uses the is Hermitian Nondegenerate neg trace Zero smul inv skew Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermitianNondegenerateNegTraceZeroSmulInvSkewHStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermitianNondegenerateNegTraceZeroSmulInvSkewHStatement.lean#L11-L14

import Mathlib
import Definitions.hex_12.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianNondegenerateNegTraceZeroSmulInvSkewH
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianNondegenerateNegTraceZeroSmulInvSkewHStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isHermitianNondegenerate_neg_traceZero_smul_inv_skewHermitian : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (J : Matrix (Fin d) (Fin d) E), (∀ i j, σ (J j i) = -J i j) → IsUnit J.det → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
    IsHermND σ (-ξ₀ • J⁻¹) := by sorry
