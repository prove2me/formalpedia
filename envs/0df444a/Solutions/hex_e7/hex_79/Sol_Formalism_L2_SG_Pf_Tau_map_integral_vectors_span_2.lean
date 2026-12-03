-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Tau.map_integral_vectors_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:25.361319+00:00
-- url     : https://prove2.me/submissions/9cd34a33-3aed-4bab-92a4-f2fa638fd4e9

import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_57.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_PacketConditionsClosed
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Theorems.hex_58.hex_10.Thm_Formalism_L2_SG_Pf_Tau_blockTransform_single
import Theorems.hex_6f.hex_10.Thm_Formalism_L2_SG_Pf_Tau_blockBasis_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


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
variable {I j}
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution (R : InfinitePlace I.F → Matrix (Fin j) (Fin j) ℂ) (hR : ∀ v, (R v).det ≠ 0) :
    (t8O I j).map (t8Th R).toIntLinearMap = Submodule.span ℤ (Set.range (blockBasis R hR)) := by
  rw [t8O, Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun p => ?_))
  show t8Th R (Pi.single p.1 (integralBasis I.E p.2)) = blockBasis R hR p
  rw [blockTransform_single, blockBasis_apply]
end Formalism.L2.SG.Pf.Tau
