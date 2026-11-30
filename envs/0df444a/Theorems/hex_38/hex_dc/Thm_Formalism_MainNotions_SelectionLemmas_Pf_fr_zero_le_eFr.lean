-- Prove2me | Theorems.hex_38.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_zero_le_eFr
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.fr_zero_le_eFr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:56.053869+00:00
-- url     : https://prove2.me/theorems/38dc3698-3cab-5056-9620-d3f96d61088e
-- title:
--   Pf: fr zero le e Fr
-- statement:
--   The Pf construction uses the fr zero le e Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L157-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L157-L158

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.fr_zero_le_eFr [NeZero r] (hV : F.Valid L₁ N₁) (j : ℤ) : F.fr j 0 ≤ eFr F j := by sorry
