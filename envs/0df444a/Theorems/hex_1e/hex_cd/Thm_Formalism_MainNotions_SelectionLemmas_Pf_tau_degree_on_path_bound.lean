-- Prove2me | Theorems.hex_1e.hex_cd.Thm_Formalism_MainNotions_SelectionLemmas_Pf_tau_degree_on_path_bound
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.tau_degree_on_path_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:58.335046+00:00
-- url     : https://prove2.me/theorems/1ecd257c-ce7e-58b6-9dfc-cea141890f07
-- title:
--   Pf: tau degree on path bound
-- statement:
--   The Pf construction uses the tau degree on path bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DminusLeBeS.lean#L99-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DminusLeBeS.lean#L99-L129

import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound
import Definitions.hex_e2.hex_25.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_LDigits
import Definitions.hex_2a.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DminusLeBeS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.tau_degree_on_path_bound : TauDegreeOnPathBound := by sorry
