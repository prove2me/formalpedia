-- Prove2me | Theorems.hex_2f.hex_c2.Thm_Formalism_MainNotions_ColumnSystems_Pf_chW_ne_chU
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chW_ne_chU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:44:19.512604+00:00
-- url     : https://prove2.me/theorems/2fc256c8-90c2-5e4b-a2c8-95f8b9439450
-- title:
--   Pf: ch W ne ch U
-- statement:
--   The Pf construction uses the ch W ne ch U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L21-L24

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

theorem Formalism.MainNotions.ColumnSystems.Pf.chW_ne_chU (i : Fin s) : chW i ≠ chU s := by sorry
