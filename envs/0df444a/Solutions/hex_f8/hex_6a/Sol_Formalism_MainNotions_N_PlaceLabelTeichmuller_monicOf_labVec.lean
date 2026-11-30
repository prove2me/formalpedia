-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.monicOf_labVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:46.214596+00:00
-- url     : https://prove2.me/submissions/c84ff773-7391-45c2-9805-b03e86054693

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
import Theorems.hex_6c.hex_91.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_monicOf_coeffs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG'
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG'
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution (σ' : D.ntypes.Par) (kv : Σ k : Fin 2, D.nd.PlG k) :
    Formalism.CyclotomicNorms.monicOf (labVec D σ' kv) = D.ntypes.labPar kv.1 σ' kv.2 :=
  Formalism.CyclotomicNorms.Sqf.monicOf_coeffs _ (D.ntypes.labPar_monic _ _ _).1 (D.ntypes.labPar_monic _ _ _).2
end Formalism.MainNotions.N.PlaceLabelTeichmuller
