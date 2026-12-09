-- Prove2me | Theorems.hex_1d.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_ch_cases
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ch_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:12:48.74927+00:00
-- url     : https://prove2.me/theorems/1db7acf3-df97-537f-a3b9-d8a15e9f41d1
-- title:
--   Pf: ch cases
-- statement:
--   The Pf construction uses the ch cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RestSegCoreOfNum.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RestSegCoreOfNum.lean#L32-L38

import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_BlockYZeroLeOfBound
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_8d.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCoreOfNum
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

theorem Formalism.MainNotions.ColumnSystems.Pf.ch_cases {s : ℕ} (a : Fin (2 * s + 1)) : a = chU s ∨ (∃ i : Fin s, a = chW i) ∨ ∃ i : Fin s, a = chE i := by sorry
