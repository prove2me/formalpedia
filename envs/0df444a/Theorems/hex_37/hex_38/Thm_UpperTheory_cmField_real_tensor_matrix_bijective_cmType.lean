-- Prove2me | Theorems.hex_37.hex_38.Thm_UpperTheory_cmField_real_tensor_matrix_bijective_cmType
-- name    : UpperTheory.cmField_real_tensor_matrix_bijective_cmType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:28.606766+00:00
-- url     : https://prove2.me/theorems/3738bf2d-76fd-56bf-81d3-98d86db3040d
-- title:
--   Upper Theory: cm Field real tensor matrix bijective cm Type
-- statement:
--   The Upper Theory construction uses the cm Field real tensor matrix bijective cm Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceEmbeddings/CmFieldRealTensorMatrixBijectiveCmType.lean#L57-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceEmbeddings/CmFieldRealTensorMatrixBijectiveCmType.lean#L57-L79

import Mathlib
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_OrientEv
import Definitions.hex_9b.hex_86.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldRealTensorBijectiveCmType
import Definitions.hex_92.hex_d8.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldRealTensorMatrixBijectiveCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.W2.Seed UpperTheory.Gal.W2.Seed.Ori
open scoped TensorProduct

theorem UpperTheory.cmField_real_tensor_matrix_bijective_cmType :
    TraceType → ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ), Function.Bijective (fun (z : ℝ ⊗[ℚ] Matrix (Fin n) (Fin n) E) (τ : Phi A) => evM τ.1 z) := by sorry
