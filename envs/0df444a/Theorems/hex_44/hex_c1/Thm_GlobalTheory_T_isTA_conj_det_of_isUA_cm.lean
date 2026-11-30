-- Prove2me | Theorems.hex_44.hex_c1.Thm_GlobalTheory_T_isTA_conj_det_of_isUA_cm
-- name    : GlobalTheory.T.isTA_conj_det_of_isUA_cm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:29:22.302278+00:00
-- url     : https://prove2.me/theorems/44c1c27e-03d0-5c2a-91fd-07885837b9c1
-- title:
--   T: is TA conj det of is UA cm
-- statement:
--   The T construction uses the is TA conj det of is UA cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDetIsTAStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDetIsTAStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetIsTA
import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetIsTAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTA_conj_det_of_isUA_cm : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (g : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)), G.det ≠ 0 → IsUA (IsCMField.complexConj E) G g → IsTA (IsCMField.complexConj E) g.det := by sorry
