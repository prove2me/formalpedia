-- Prove2me | Theorems.hex_1e.hex_65.Thm_Formalism_CohomologicalDescent_SL2BinomialLattices_maxVal_thirteen_eq_sup
-- name    : Formalism.CohomologicalDescent.SL2BinomialLattices.maxVal_thirteen_eq_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T22:59:27.607799+00:00
-- url     : https://prove2.me/theorems/1e6505f7-8ffb-403d-8be7-8427ef2667ce
-- title:
--   SL2 Binomial Lattices: max Val thirteen eq sup
-- statement:
--   The SL2 Binomial Lattices construction uses the max Val thirteen eq sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/SL2BinomialLattices.lean#L273-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/SL2BinomialLattices.lean#L273-L291

import Definitions.hex_bf.hex_a4.Def_Formalism_PieriBlockIdeals_ExponentBoundCounterexample
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_b5.hex_8f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CountLeftInvSeqAlternatingWordEven
import Definitions.hex_ed.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_MaxValEqZeroOfLt
import Definitions.hex_a6.hex_ee.Def_Formalism_RankGapBounds_RankGapProofs_FormsTensorLocalization
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial CategoryTheory TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.SL2BinomialLattices
open Formalism.GradedWeylDivisibility Formalism.RankGapBounds.JumpSetsAlt Formalism.CohomologicalDescent.LA
universe u v u' v'

theorem Formalism.CohomologicalDescent.SL2BinomialLattices.maxVal_thirteen_eq_sup (n : ℕ) (hn : n < 169) :
    Formalism.RankGapBounds.JumpSetsAlt.maxVal 13 n =
      (Finset.range (n + 1)).sup fun i => if 13 ≤ i % 13 + (n - i) % 13 then 1 else 0 := by sorry
