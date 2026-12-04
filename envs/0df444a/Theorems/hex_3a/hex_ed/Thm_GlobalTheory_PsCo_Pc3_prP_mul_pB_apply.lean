-- Prove2me | Theorems.hex_3a.hex_ed.Thm_GlobalTheory_PsCo_Pc3_prP_mul_pB_apply
-- name    : GlobalTheory.PsCo.Pc3.prP_mul_pB_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:05.597587+00:00
-- url     : https://prove2.me/theorems/3aedd21e-a13e-505b-b033-b595ec77b145
-- title:
--   Pc3: pr P mul p B apply
-- statement:
--   The Pc3 construction uses the pr P mul p B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean#L30-L33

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

theorem GlobalTheory.PsCo.Pc3.prP_mul_pB_apply (ε : Fin n → Bool) (B : Mode ε → ℂ) (i j : Fin n) :
    (prP ε * pB ε B) i j = if ε i = true ∧ ε j = false then bExt ε B (i, j) else 0 := by sorry
