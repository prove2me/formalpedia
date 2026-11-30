-- Prove2me | solution 1 for Formalism.MainNotions.ElementDenominator.CongruenceModules.local_theorem_of_good_extensions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:19:02.40951+00:00
-- url     : https://prove2.me/submissions/b21a1cd0-eb8a-41f1-9b32-492102093a8c

import Definitions.hex_ce.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheoremOfExplicit
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Definitions.hex_3a.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfGoodExtensions
import Theorems.hex_11.hex_bf.Thm_Formalism_MainNotions_ElementDenominator_CongruenceModules_thmA_of_claim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator
namespace Formalism.MainNotions.ElementDenominator.CongruenceModules
theorem _root_.solution (D : D7) (C : ℝ) (hC : 160 ≤ C) (H : LocalTheoremAtGoodExtensions D) : Conclusion1 D C :=
  fun l _ hl K LL hg => thmA_of_claim (D.loc l) K LL hl C hC (H l hl K LL hg)
end Formalism.MainNotions.ElementDenominator.CongruenceModules
