-- Prove2me | solution 1 for GlobalTheory.T.unitary_stabiliser_embedding_norm_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:30.705454+00:00
-- url     : https://prove2.me/submissions/d43697ad-91fc-40fd-b611-a5cdd117bb38

import Mathlib
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_6d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLawsStatement
import Theorems.hex_9b.hex_99.Thm_GlobalTheory_SepReal_embLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EmbLaws := by
  first | exact @GlobalTheory.SepReal.embLaws | exact GlobalTheory.SepReal.embLaws | (intros; apply GlobalTheory.SepReal.embLaws <;> assumption)
end _root_.GlobalTheory.T
