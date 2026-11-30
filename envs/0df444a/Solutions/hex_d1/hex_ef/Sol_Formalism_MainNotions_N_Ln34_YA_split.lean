-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.YA_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:30.802381+00:00
-- url     : https://prove2.me/submissions/f7c009ab-3697-4e34-bb40-474923fb73d9

import Definitions.hex_97.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_LamPS
import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis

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
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (l e s h' S η : ℕ) :
    YA l e s h' S η = (rhoA l e h' + sigA l s h') + (sigA l s h' +
      (2 * sigA l s h' + kapA l e h' S + rhoA l e h' + max (2 * sigA l s h') (ycA l h' η))) := by
  unfold YA
  ring
end Formalism.MainNotions.N.Ln34
