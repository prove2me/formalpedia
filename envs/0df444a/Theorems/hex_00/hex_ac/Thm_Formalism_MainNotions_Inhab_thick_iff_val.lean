-- Prove2me | Theorems.hex_00.hex_ac.Thm_Formalism_MainNotions_Inhab_thick_iff_val
-- name    : Formalism.MainNotions.Inhab.thick_iff_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:07:54.716067+00:00
-- url     : https://prove2.me/theorems/00ac66f6-1640-5187-8ae2-cf5208396e57
-- title:
--   Inhab: thick iff val
-- statement:
--   The Inhab construction uses the thick iff val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L128-L141

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf

theorem Formalism.MainNotions.Inhab.thick_iff_val {D D' : D7} (he : D.R.toFrame = D'.R.toFrame) (hT2 : D.host.T2 = D'.host.T2)
    (hu0 : D.host.u0.val = D'.host.u0.val) (t : G.HH D) (t' : G.HH D') (ht : t.val = t'.val) :
    G.IsThickPl D (true, t) ↔ G.IsThickPl D' (true, t') := by sorry
