-- Prove2me | Theorems.hex_44.hex_b9.Thm_GlobalTheory_SignedHC_exGrid_interlace
-- name    : GlobalTheory.SignedHC.exGrid_interlace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:20.087347+00:00
-- url     : https://prove2.me/theorems/44b9a1ee-c8e7-5dcc-89c3-746497ac13f4
-- title:
--   Signed HC: ex Grid interlace
-- statement:
--   The Signed HC construction uses the ex Grid interlace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1049-L1051
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1049-L1051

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

theorem GlobalTheory.SignedHC.exGrid_interlace : HeInterlace exGrid.lam exGrid.parD0 ∧
    StrictInterlace (exGrid.weightX 2) (entries (exGrid.parD 2 2)) ∧
    ¬ StrictInterlace (exGrid.weightX 1) (entries (exGrid.parD 2 2)) := by sorry
