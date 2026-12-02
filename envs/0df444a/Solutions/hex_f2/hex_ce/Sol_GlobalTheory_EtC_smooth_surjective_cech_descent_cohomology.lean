-- Prove2me | solution 1 for GlobalTheory.EtC.smooth_surjective_cech_descent_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:02:48.326595+00:00
-- url     : https://prove2.me/submissions/2759ccee-0d19-4015-9279-c0cc98069485

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoHypercohomologyBijectiveStatement
import Definitions.hex_26.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSmoothSurjectiveStatement
import Definitions.hex_a6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomology
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_T_chains_cechNerve_quasiIso_of_smooth_surjective
import Theorems.hex_6b.hex_92.Thm_GlobalTheory_T_quasiIso_hypercohomology_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : A2 := by
  intro R _ Y X f _ _ F n
  haveI : QuasiIso ((chains R).map (cechAug f)) := GlobalTheory.T.chains_cechNerve_quasiIso_of_smooth_surjective R f
  exact GlobalTheory.T.quasiIso_hypercohomology_bijective R ((chains R).map (cechAug f)) F n
end GlobalTheory.EtC
