-- Prove2me | Theorems.hex_22.hex_fd.Thm_Formalism_MainNotions_N_Ln34_uniformiser_ring_of_hypotheses
-- name    : Formalism.MainNotions.N.Ln34.uniformiser_ring_of_hypotheses
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:35:08.515179+00:00
-- url     : https://prove2.me/theorems/22fd540f-6c8c-595d-a988-2b01c140edf3
-- title:
--   Ln34: uniformiser ring of hypotheses
-- statement:
--   The Ln34 construction uses the uniformiser ring of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniformiserRingOfHypotheses.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniformiserRingOfHypotheses.lean#L9-L25

import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
import Definitions.hex_57.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniformiserRingOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules

theorem Formalism.MainNotions.N.Ln34.uniformiser_ring_of_hypotheses (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h1 : adm1 D HW F Cm) : p9R D HW := by sorry
