-- Prove2me | Theorems.hex_18.hex_4a.Thm_GlobalTheory_UnRepCheck_congAtA_bot
-- name    : GlobalTheory.UnRepCheck.congAtA_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:00.129032+00:00
-- url     : https://prove2.me/theorems/184a7a56-3ad9-5670-8601-b1d3095d3c59
-- title:
--   Un Rep Check: cong At A bot
-- statement:
--   The Un Rep Check construction uses the cong At A bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L77-L86

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]

theorem GlobalTheory.UnRepCheck.congAtA_bot {n N D : ℕ} (k : Matrix (Fin n) (Fin n) (RA F E)) :
    CongAtA F (⊥ : Submodule (𝓞 E) (Fin n → E)) N D k := by sorry
