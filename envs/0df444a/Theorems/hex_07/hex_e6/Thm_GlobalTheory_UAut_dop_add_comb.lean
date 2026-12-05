-- Prove2me | Theorems.hex_07.hex_e6.Thm_GlobalTheory_UAut_dop_add_comb
-- name    : GlobalTheory.UAut.dop_add_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:59:42.517476+00:00
-- url     : https://prove2.me/theorems/07e6985f-6491-50af-9387-f9105dee29e8
-- title:
--   UAut: dop add comb
-- statement:
--   The UAut construction uses the dop add comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L16-L18

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.dop_add_comb (z z' : List (ℝ → GAd σ J) →₀ ℂ) (f : GAd σ J → ℂ) : dop (z + z') f = dop z f + dop z' f := by sorry
