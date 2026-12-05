-- Prove2me | Theorems.hex_38.hex_e4.Thm_GlobalTheory_UAut_dop_zero_comb
-- name    : GlobalTheory.UAut.dop_zero_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:00:55.770849+00:00
-- url     : https://prove2.me/theorems/38e45af4-56f2-55c3-89b5-eb408c9de338
-- title:
--   UAut: dop zero comb
-- statement:
--   The UAut construction uses the dop zero comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L26-L28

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

theorem GlobalTheory.UAut.dop_zero_comb (f : GAd σ J → ℂ) : dop (0 : List (ℝ → GAd σ J) →₀ ℂ) f = 0 := by sorry
