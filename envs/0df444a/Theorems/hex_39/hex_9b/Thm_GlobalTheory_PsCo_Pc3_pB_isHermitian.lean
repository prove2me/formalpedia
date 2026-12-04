-- Prove2me | Theorems.hex_39.hex_9b.Thm_GlobalTheory_PsCo_Pc3_pB_isHermitian
-- name    : GlobalTheory.PsCo.Pc3.pB_isHermitian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:36:59.98107+00:00
-- url     : https://prove2.me/theorems/399b66ff-077e-5f72-ae0f-492448da79f9
-- title:
--   Pc3: p B is Hermitian
-- statement:
--   The Pc3 construction uses the p B is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L52-L55

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_67.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PsCo.Pc1
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
variable {n : ℕ}

theorem GlobalTheory.PsCo.Pc3.pB_isHermitian (ε : Fin n → Bool) (B : Mode ε → ℂ) : (pB ε B).IsHermitian := by sorry
