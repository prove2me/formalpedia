-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.relation_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:52.570915+00:00
-- url     : https://prove2.me/submissions/f7c3c439-c499-4c2b-9e73-b0fb230cea97

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_de.hex_8d.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_relation_lemma_iff
import Theorems.hex_30.hex_03.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_relation_lemma_at_of_large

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
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
open Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i) (S : IdempotentChoiceData N i)
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (hG : GoodCongruenceObjects N r ρ π S) : QuotientHomNonvanishingBound N r π S := (relation_lemma_iff N r π S).2 fun g hg => relation_lemma_at_of_large N r ρ π S hG g hg
end Formalism.MainNotions.LargeLevelLemmas.Br
