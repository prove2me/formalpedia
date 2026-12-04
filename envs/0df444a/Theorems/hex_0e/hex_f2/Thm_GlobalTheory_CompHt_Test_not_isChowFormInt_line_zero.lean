-- Prove2me | Theorems.hex_0e.hex_f2.Thm_GlobalTheory_CompHt_Test_not_isChowFormInt_line_zero
-- name    : GlobalTheory.CompHt.Test.not_isChowFormInt_line_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:26.856956+00:00
-- url     : https://prove2.me/theorems/0ef24f95-308a-5693-8294-291081b1117a
-- title:
--   Test: not is Chow Form Int line zero
-- statement:
--   The Test construction uses the not is Chow Form Int line zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L31-L44

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal

theorem GlobalTheory.CompHt.Test.not_isChowFormInt_line_zero {K : Type} [Field K] {δ : ℕ} {g : MvPolynomial (Fin (0 + 1) × Fin 2) K}
    (hf' : IsChowFormInt (⊥ : Ideal (MvPolynomial (Fin 2) K)) 0 δ g) : False := by sorry
