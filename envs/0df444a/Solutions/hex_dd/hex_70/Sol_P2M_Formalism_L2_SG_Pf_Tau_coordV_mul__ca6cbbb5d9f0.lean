-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_Tau_coordV_mul__ca6cbbb5d9f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:34.901137+00:00
-- url     : https://prove2.me/submissions/afafb86c-cc38-428c-bd80-b858fed66ff6

import Definitions.hex_a3.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_SumNormMulVecSqLe
import Definitions.hex_c5.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_DetGramNonneg
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Theorems.hex_4c.hex_7a.Thm_Formalism_L2_SG_Pf_Tau_uMat_mul
import Theorems.hex_0d.hex_e4.Thm_Formalism_L2_SG_Pf_Tau_uMat_one
import Theorems.hex_e7.hex_f7.Thm_Formalism_L2_SG_Pf_Tau_coordV_mul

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
open NumberField Matrix Filter Topology
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution (I : AutInst) (x : I.GA) (y : I.Ginf) (k : I.Gf) (v : InfinitePlace I.F)
    (u : Fin I.n → I.E) : coordV I x v u = uMat (y v) *ᵥ coordV I (x * (y, k)) v u := by
  rw [coordV_mul, Matrix.mulVec_mulVec, ← uMat_mul, mul_inv_cancel, uMat_one, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.Tau
