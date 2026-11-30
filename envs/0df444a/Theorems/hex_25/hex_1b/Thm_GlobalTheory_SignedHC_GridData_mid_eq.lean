-- Prove2me | Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq
-- name    : GlobalTheory.SignedHC.GridData.mid_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:31:49.316165+00:00
-- url     : https://prove2.me/theorems/251b1749-4453-4d8d-aa11-b6273f1e05f4
-- title:
--   Grid Data: mid eq
-- statement:
--   The Grid Data construction uses the mid eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L833-L833
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L833-L833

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
open GlobalTheory.SignedHC.GridData
variable (G : GridData)

theorem GlobalTheory.SignedHC.GridData.mid_eq {i : ℕ} (hi : 1 ≤ i) : G.mid i = G.a i + G.ga / 2 := by sorry
