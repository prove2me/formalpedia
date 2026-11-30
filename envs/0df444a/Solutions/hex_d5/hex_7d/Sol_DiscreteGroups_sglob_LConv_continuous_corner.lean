-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.continuous_corner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:59:06.714183+00:00
-- url     : https://prove2.me/submissions/ff5d8602-4e8d-4af7-aaff-126da18a0817

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_b9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankinSelbergTestFunction
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_c1.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_BlockTriangularLevi
import Definitions.hex_ef.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGlue
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_92.Thm_GlobalTheory_SmGL_continuous_leviEmb
import Theorems.hex_44.hex_d9.Thm_GlobalTheory_SmGL_continuous_leviTwo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution (m : ℕ) : Continuous (corner : GL (Fin m) k → GL (Fin (m + 1)) k) :=
  (continuous_leviEmb k _).comp ((continuous_leviTwo k).comp (continuous_id.prodMk continuous_const))
end DiscreteGroups.sglob.LConv
