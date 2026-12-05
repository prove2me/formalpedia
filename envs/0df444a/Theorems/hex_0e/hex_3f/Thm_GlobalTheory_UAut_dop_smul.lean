-- Prove2me | Theorems.hex_0e.hex_3f.Thm_GlobalTheory_UAut_dop_smul
-- name    : GlobalTheory.UAut.dop_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:57:54.050646+00:00
-- url     : https://prove2.me/theorems/0e3fd5fa-e80c-5724-a14f-d06c39192eb7
-- title:
--   UAut: dop smul
-- statement:
--   The UAut construction uses the dop smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfIsSm.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfIsSm.lean#L88-L92

import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]

theorem GlobalTheory.UAut.dop_smul (z : List (ℝ → GAd σ J) →₀ ℂ) (a : ℂ) (f : GAd σ J → ℂ) : dop z (a • f) = a • dop z f := by sorry
