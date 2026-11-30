-- Prove2me | Theorems.hex_24.hex_1f.Thm_GlobalTheory_UnRepCheck_suppSplit_inv
-- name    : GlobalTheory.UnRepCheck.suppSplit_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:44:05.523582+00:00
-- url     : https://prove2.me/theorems/241f5100-def9-41de-b4bb-58f786acea39
-- title:
--   Un Rep Check: supp Split inv
-- statement:
--   The Un Rep Check construction uses the supp Split inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L147-L152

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

theorem GlobalTheory.UnRepCheck.suppSplit_inv (c : E ≃ₐ[F] E) {n N : ℕ} {h : GL (Fin n) (RA F E)} (hh : SuppSplit c N h.1) :
    SuppSplit c N (h⁻¹).1 := by sorry
