-- Prove2me | solution 2 for GlobalTheory.TheoremTB.tb_assembled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:17:09.279157+00:00
-- url     : https://prove2.me/submissions/ee8d72c0-c5f4-40ff-9286-492cfcd985ef

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_86.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBoundStatement
import Definitions.hex_18.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightGoodReductionAtPrimeStatement
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedTorsionClassTheoremGoodCase
import Theorems.hex_46.hex_95.Thm_GlobalTheory_T_crystalline_extension_class_bound
import Theorems.hex_ce.hex_10.Thm_GlobalTheory_T_weight_good_reduction_at_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.TheoremTB
namespace GlobalTheory.TheoremTB
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
    admitted D HW F → Conclusion5 D → Conclusion4 D HW F := by
  intro D HW F hA h5 l _ K s LL h
  exact ⟨GlobalTheory.T.crystalline_extension_class_bound D HW F hA l K s LL h, GlobalTheory.T.weight_good_reduction_at_prime D HW F hA h5 l K s LL h⟩
end GlobalTheory.TheoremTB
