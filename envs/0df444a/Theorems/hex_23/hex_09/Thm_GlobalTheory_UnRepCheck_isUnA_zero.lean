-- Prove2me | Theorems.hex_23.hex_09.Thm_GlobalTheory_UnRepCheck_isUnA_zero
-- name    : GlobalTheory.UnRepCheck.isUnA_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:22.53181+00:00
-- url     : https://prove2.me/theorems/230941e0-dff3-4135-a705-3aa7b8756bad
-- title:
--   Un Rep Check: is Un A zero
-- statement:
--   The Un Rep Check construction uses the is Un A zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L59-L60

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

theorem GlobalTheory.UnRepCheck.isUnA_zero (c : E ≃ₐ[F] E) {n : ℕ} (g : Matrix (Fin n) (Fin n) (RA F E)) : IsUnA c 0 g := by sorry
