-- Prove2me | solution 1 for GlobalTheory.Published.kFiniteVectorsSmooth_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:36:37.195478+00:00
-- url     : https://prove2.me/submissions/e0f26f30-cc4e-41b5-a249-d3b9ba071153

import Mathlib
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmooth
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_1c.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmoothHypDet
import Theorems.hex_2a.hex_7b.Thm_GlobalTheory_KFinSmoothModel_smoothVec_of_kFin
import Theorems.hex_c9.hex_fa.Thm_GlobalTheory_KFinSmoothModel_kFin_dRep
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_GKModule_isKStableOn_kFinVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open GlobalTheory.KFinSmoothModel
namespace GlobalTheory.Published
theorem _root_.solution : KFiniteVectorsSmooth := fun _ ε _ _ _ _ π h =>
  ⟨fun _ hv => smoothVec_of_kFin h hv, fun _ hv => hv, GlobalTheory.GKModule.isKStableOn_kFinVec ε π,
    fun _ hX _ hv => kFin_dRep h hv hX⟩
end GlobalTheory.Published
