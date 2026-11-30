-- Prove2me | Theorems.hex_37.hex_be.Thm_GlobalTheory_unitarySigns_haar_isMulRightInvariant
-- name    : GlobalTheory.unitarySigns_haar_isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:48:40.494686+00:00
-- url     : https://prove2.me/theorems/37bee477-70fc-501b-9400-048b747f36d1
-- title:
--   Global Theory: unitary Signs haar is Mul Right Invariant
-- statement:
--   The Global Theory construction uses the unitary Signs haar is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySignsHaarIsMulRightInvariant.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySignsHaarIsMulRightInvariant.lean#L8-L14

import Mathlib
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySignsHaarIsMulRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory

theorem GlobalTheory.unitarySigns_haar_isMulRightInvariant :
    ∀ (n : ℕ) (ε : Fin n → Bool) (μ : MeasureTheory.Measure (Formalism.REAL.UJ ε)) [μ.IsHaarMeasure],
      μ.IsMulRightInvariant := by sorry
