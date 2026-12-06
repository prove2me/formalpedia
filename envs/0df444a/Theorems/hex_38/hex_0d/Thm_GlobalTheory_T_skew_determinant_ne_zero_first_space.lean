-- Prove2me | Theorems.hex_38.hex_0d.Thm_GlobalTheory_T_skew_determinant_ne_zero_first_space
-- name    : GlobalTheory.T.skew_determinant_ne_zero_first_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:27:47.505576+00:00
-- url     : https://prove2.me/theorems/380dd6d8-7b10-587f-b607-2d2c55a947f8
-- title:
--   T: skew determinant ne zero first space
-- statement:
--   The T construction uses the skew determinant ne zero first space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewDeterminantNeZeroFirstSpaceStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewDeterminantNeZeroFirstSpaceStatement.lean#L11-L13

import Mathlib
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_c3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpaceStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.skew_determinant_ne_zero_first_space : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (X : Spc F E n) (r s : ℕ), X.IsSkew σ B r s → X.J.det ≠ 0 := by sorry
