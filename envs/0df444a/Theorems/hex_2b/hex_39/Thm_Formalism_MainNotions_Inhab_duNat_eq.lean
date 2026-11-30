-- Prove2me | Theorems.hex_2b.hex_39.Thm_Formalism_MainNotions_Inhab_duNat_eq
-- name    : Formalism.MainNotions.Inhab.duNat_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:09.430365+00:00
-- url     : https://prove2.me/theorems/2b39b420-a1e0-550f-9466-a68d3ee94221
-- title:
--   Inhab: du Nat eq
-- statement:
--   The Inhab construction uses the du Nat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L108-L109

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset

theorem Formalism.MainNotions.Inhab.duNat_eq (hM : MassIntegral) {R : Ranks} (H : Host R) (hH : GSplit H) {Tau : Type} [Fintype Tau]
    (hc : Tau → HCParam R) : (duNat hM H hH hc : ℝ) = duStarH H hc := by sorry
