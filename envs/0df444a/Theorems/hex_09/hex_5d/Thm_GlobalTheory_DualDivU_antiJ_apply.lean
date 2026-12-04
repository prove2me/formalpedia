-- Prove2me | Theorems.hex_09.hex_5d.Thm_GlobalTheory_DualDivU_antiJ_apply
-- name    : GlobalTheory.DualDivU.antiJ_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:57:15.940914+00:00
-- url     : https://prove2.me/theorems/095d5a1a-fc75-5f7f-86a9-ff3712956f72
-- title:
--   Dual Div U: anti J apply
-- statement:
--   The Dual Div U construction uses the anti J apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L32-L38

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.DualDivU
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.DualDivU.antiJ_apply (i j : Fin n) : antiJ L n i j = if j = i.rev then 1 else 0 := by sorry
