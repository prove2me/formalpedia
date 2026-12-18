-- Prove2me | Theorems.hex_1e.hex_7c.Thm_GlobalTheory_Ord2_CoefDual_dualModule_apply
-- name    : GlobalTheory.Ord2.CoefDual.dualModule_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:26:31.2443+00:00
-- url     : https://prove2.me/theorems/1e7c2109-f66d-5193-9336-d88e8345f5c0
-- title:
--   Coef Dual: dual Module apply
-- statement:
--   The Coef Dual construction uses the dual Module apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefDualFreeRankOne.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefDualFreeRankOne.lean#L21-L22

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_de.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefDualFreeRankOne
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.HV
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CoefDual
variable (l : ℕ) [Fact l.Prime] (c : Coef l)

theorem GlobalTheory.Ord2.CoefDual.dualModule_apply (a : c.O) (f : c.O →ₗ[ℤ_[l]] ℤ_[l]) (x : c.O) :
    (letI := dualModule l c; a • f) x = f (a * x) := by sorry
