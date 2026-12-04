-- Prove2me | Theorems.hex_37.hex_e9.Thm_Formalism_MainNotions_TestSideCounting_plane_gram_of_admitted
-- name    : Formalism.MainNotions.TestSideCounting.plane_gram_of_admitted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:35:17.085852+00:00
-- url     : https://prove2.me/theorems/37e9bf0f-075c-5299-a83c-3246e3bd12d4
-- title:
--   Test Side Counting: plane gram of admitted
-- statement:
--   The Test Side Counting construction uses the plane gram of admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Closed.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Closed.lean#L34-L40

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.plane_gram_of_admitted (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hA : tableLineDegreeFive.admitted D CLa Ck Crk Cdeg) {CH : ℝ} (hCH : 26 ≤ CH) :
    PlaneGramData.aux₃ D CH 2 24 60 := by sorry
