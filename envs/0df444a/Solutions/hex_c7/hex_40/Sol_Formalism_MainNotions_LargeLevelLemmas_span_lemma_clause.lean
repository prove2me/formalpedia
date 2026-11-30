-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.span_lemma_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:23:17.566484+00:00
-- url     : https://prove2.me/submissions/3ff15dea-3d47-4d80-b665-3e35ff9c0132

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_8a.hex_9f.Thm_Formalism_MainNotions_N_Inst_span_lemma_of_charpoly_coeffs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.LargeLevelLemmas
theorem _root_.solution (h : Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG1 i r) : CharpolyCoeffsLemmaFamily i r := Formalism.MainNotions.N.Inst.span_lemma_of_charpoly_coeffs D.nd r h
end Formalism.MainNotions.LargeLevelLemmas
