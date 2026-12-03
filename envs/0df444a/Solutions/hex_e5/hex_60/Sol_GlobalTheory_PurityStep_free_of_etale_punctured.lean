-- Prove2me | solution 1 for GlobalTheory.PurityStep.free_of_etale_punctured
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:37.46128+00:00
-- url     : https://prove2.me/submissions/adad467e-fedd-4d2f-8512-7cdd943c95f5

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorQuotientSmulTopOfFree
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_52.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLocaStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFreeOfCompleteRegularLocalStatement
import Definitions.hex_73.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthGeThreeFiniteEtalePuncturedRegularStatement
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosStatement
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEQuotientMapSpanSingletonStatement
import Definitions.hex_eb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleQuotientOfEtalePuncturedStatement
import Definitions.hex_fb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFreeOfRegularOfFreeQuotientLocalStatement
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfEtalePunctured
import Theorems.hex_d9.hex_dd.Thm_GlobalTheory_PurityStep_purityFree_of_ringKrullDim
import Theorems.hex_bd.hex_b4.Thm_P2M_GlobalTheory_T_modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing__bc1a395e6495


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityStep
namespace GlobalTheory.PurityStep
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A] [Module.Finite R A] [FaithfulSMul R A], (((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R) → 3 ≤ ringKrullDim R → (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → Module.Free R A := by
  intro R A _ _ _ _ _ _ _ _ _ _ hreg hd het
  haveI : IsRegularLocalRing R := (isRegularLocalRing_iff R).mpr hreg
  refine purityFree_of_ringKrullDim _ R hreg.symm A (GlobalTheory.T.modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing' R A (le_trans (by norm_num) hd)) het
end GlobalTheory.PurityStep
