-- Prove2me | Theorems.hex_22.hex_20.Thm_Formalism_L2_SG_Pf_Tau_linearComb_single
-- name    : Formalism.L2.SG.Pf.Tau.linearComb_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:16.901577+00:00
-- url     : https://prove2.me/theorems/2220aa55-52d2-5b67-a970-068e497182e4
-- title:
--   Tau: linear Comb single
-- statement:
--   The Tau construction uses the linear Comb single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MinkowskiSubmoduleShortVector.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MinkowskiSubmoduleShortVector.lean#L79-L82

import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Definitions.hex_b3.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_T8m
import Definitions.hex_5b.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MinkowskiSubmoduleShortVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module MeasureTheory
open scoped ComplexOrder Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S

theorem Formalism.L2.SG.Pf.Tau.linearComb_single {n j : ℕ} {E : Type} [Field E] (b : Fin j → Fin n → E) (k : Fin j) (c : E) :
    linearCombinationOfRows b (Pi.single k c) = c • b k := by sorry
