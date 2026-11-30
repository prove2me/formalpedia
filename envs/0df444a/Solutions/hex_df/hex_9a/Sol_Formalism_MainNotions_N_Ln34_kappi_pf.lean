-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.kappi_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:42.393867+00:00
-- url     : https://prove2.me/submissions/3ed60c37-f5c9-4970-8dfe-8a7709343c09

import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
import Theorems.hex_98.hex_0c.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_main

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
theorem _root_.solution : KapPiStep := by
  intro D HW F Cm CA CB CK _ l _ hl K LL hG π' E _ h' S up b c hb hbh
  exact kapPiPf_main hl _ (HW l) K LL hG h' S up b c hb hbh
end Formalism.MainNotions.N.Ln34
