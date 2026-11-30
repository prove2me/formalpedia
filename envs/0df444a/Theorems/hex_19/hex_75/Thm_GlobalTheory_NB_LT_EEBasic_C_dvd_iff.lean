-- Prove2me | Theorems.hex_19.hex_75.Thm_GlobalTheory_NB_LT_EEBasic_C_dvd_iff
-- name    : GlobalTheory.NB.LT.EEBasic.C_dvd_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:22:35.221854+00:00
-- url     : https://prove2.me/theorems/1975b34f-d7c8-47c5-9a92-85527ff36ecb
-- title:
--   EEBasic: C dvd iff
-- statement:
--   The EEBasic construction uses the C dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CDvdOfDvdXPowMul.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CDvdOfDvdXPowMul.lean#L54-L61

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT GlobalTheory.NB.LT.EEBasic
variable {O : Type} [CommRing O]

theorem GlobalTheory.NB.LT.EEBasic.C_dvd_iff (c : O) (a : O⟦X⟧) : C c ∣ a ↔ ∀ n, c ∣ coeff n a := by sorry
