-- Prove2me | solution 1 for Formalism.L2.SG.Pf.QuotMeasExists.quotM_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:35.528037+00:00
-- url     : https://prove2.me/submissions/2efd62bd-9d42-495b-b013-3e0e66c8e8a5

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Theorems.hex_8a.hex_c6.Thm_Formalism_L2_SG_Pf_QuotMeasExists_quotM_existsSF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.QuotMeasExists
variable {m : ℕ}
namespace Formalism.L2.SG.Pf.QuotMeasExists
theorem _root_.solution {m : ℕ} {G S : Set (Matrix (Fin m) (Fin m) ℂ)} (hG : PI.IsMatGroup G)
    (hS : PI.IsMatGroup S) (hSG : S ⊆ G)
    {μG μS : Measure (PI.MtM m)} (hμG : PI.IsHaarOnM G μG) (hμS : PI.IsHaarOnM S μS) :
    ∃ ν : Measure (PI.MtM m), PI.IsQuotM μG μS ν := by
  obtain ⟨ν, -, hν⟩ := quotM_existsSF hG hS hSG hμG hμS
  exact ⟨ν, hν⟩
end Formalism.L2.SG.Pf.QuotMeasExists
