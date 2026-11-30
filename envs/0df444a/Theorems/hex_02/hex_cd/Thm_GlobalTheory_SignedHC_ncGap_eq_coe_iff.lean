-- Prove2me | Theorems.hex_02.hex_cd.Thm_GlobalTheory_SignedHC_ncGap_eq_coe_iff
-- name    : GlobalTheory.SignedHC.ncGap_eq_coe_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:58:55.435131+00:00
-- url     : https://prove2.me/theorems/02cd1402-872f-541b-b807-2fa344e1c6cc
-- title:
--   Signed HC: nc Gap eq coe iff
-- statement:
--   The Signed HC construction uses the nc Gap eq coe iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L253-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L253-L256

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.ncGap_eq_coe_iff {S : SPar} {g : ℚ} : ncGap S = (g : WithTop ℚ) ↔
    (∃ x ∈ S, ∃ y ∈ S, x.2 ≠ y.2 ∧ |x.1 - y.1| = g) ∧ ∀ x ∈ S, ∀ y ∈ S, x.2 ≠ y.2 → g ≤ |x.1 - y.1| := by sorry
