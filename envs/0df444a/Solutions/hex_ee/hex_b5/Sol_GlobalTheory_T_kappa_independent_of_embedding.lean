-- Prove2me | solution 1 for GlobalTheory.T.kappa_independent_of_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:57:13.889675+00:00
-- url     : https://prove2.me/submissions/a8130d88-15c5-4f40-8ca9-9033445663d7

import Mathlib
import Definitions.hex_df.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaIndependentOfEmbedding
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaIndependentOfEmbeddingStatement
import Theorems.hex_8b.hex_57.Thm_GlobalTheory_Mean4_kap_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (p : ℕ) (τ τ' : D.what₂.Tau), kap Y p τ = kap Y p τ' := by
  first | exact @GlobalTheory.Mean4.kap_indep | exact GlobalTheory.Mean4.kap_indep | (intros; apply GlobalTheory.Mean4.kap_indep <;> assumption)
end _root_.GlobalTheory.T
