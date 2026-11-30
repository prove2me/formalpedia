-- Prove2me | Theorems.hex_03.hex_e3.Thm_Formalism_L2_SG_Pf_Tau_placeCoords_single
-- name    : Formalism.L2.SG.Pf.Tau.placeCoords_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:43:49.375274+00:00
-- url     : https://prove2.me/theorems/03e32003-a25b-5638-a8e3-c5fa58f0e0a1
-- title:
--   Tau: place Coords single
-- statement:
--   The Tau construction uses the place Coords single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/BlockDiagonalMulVecApply.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/BlockDiagonalMulVecApply.lean#L78-L84

import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_57.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_PacketConditionsClosed
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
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
variable (I : AutInst) (j : ℕ)

theorem Formalism.L2.SG.Pf.Tau.placeCoords_single (p : Σ _ : Fin j, Free.ChooseBasisIndex ℤ (𝓞 I.E)) :
    placeCoords I j (Pi.single p.1 (integralBasis I.E p.2)) = placeCoordsBasis I j p := by sorry
