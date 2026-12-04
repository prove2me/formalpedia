-- Prove2me | solution 1 for GlobalTheory.NormCompat.LocalDegOne.valued_algebraMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:48.301636+00:00
-- url     : https://prove2.me/submissions/0dcbe77f-8caf-44b2-b955-db7cea27f227

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_be.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuedMapEqOfContinuousCompletionIsoExtendingStatement
import Definitions.hex_00.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDivLocalEmbeddingCloseToOneStatement
import Definitions.hex_4b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCloseToComponentLocalDegreeOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.NormCompat GlobalTheory.NormCompat.LocalDegOne
namespace GlobalTheory.NormCompat.LocalDegOne
theorem _root_.solution {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (k : K) :
    Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
  IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k
end GlobalTheory.NormCompat.LocalDegOne
