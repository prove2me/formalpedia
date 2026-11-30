-- Prove2me | Theorems.hex_29.hex_4c.Thm_GlobalTheory_UnRepCheck_suppSplit_zero
-- name    : GlobalTheory.UnRepCheck.suppSplit_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:44:02.435077+00:00
-- url     : https://prove2.me/theorems/294cff98-2b5b-5624-a762-d816d09ca890
-- title:
--   Un Rep Check: supp Split zero
-- statement:
--   The Un Rep Check construction uses the supp Split zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L102-L110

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

theorem GlobalTheory.UnRepCheck.suppSplit_zero (c : E ≃ₐ[F] E) {n : ℕ} {h : Matrix (Fin n) (Fin n) (RA F E)} (hh : SuppSplit c 0 h) :
    h = 1 := by sorry
