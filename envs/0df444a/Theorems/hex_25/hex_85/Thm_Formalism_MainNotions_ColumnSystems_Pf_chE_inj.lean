-- Prove2me | Theorems.hex_25.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_chE_inj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chE_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:02:34.286543+00:00
-- url     : https://prove2.me/theorems/258585cf-2af9-586f-9d6d-bb4b63ba6475
-- title:
--   Pf: ch E inj
-- statement:
--   The Pf construction uses the ch E inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L35-L37

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.chE_inj {i i' : Fin s} (h : chE i = chE i') : i = i' := by sorry
