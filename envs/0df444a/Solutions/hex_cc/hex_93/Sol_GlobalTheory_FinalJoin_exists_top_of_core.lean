-- Prove2me | solution 1 for GlobalTheory.FinalJoin.exists_top_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:08:50.891399+00:00
-- url     : https://prove2.me/submissions/e7d27cc5-24bc-4809-b22e-e24bae4094c1

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_9a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCompletionOfCoreSatisfyingLaws
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
import Definitions.hex_0c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicGermValueChartIndependent
import Definitions.hex_7c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThInCuspCusp
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTopOfCore
import Theorems.hex_65.hex_60.Thm_GlobalTheory_FinalJoin_thInCusp_of_laws
import Theorems.hex_d2.hex_f5.Thm_GlobalTheory_Member_exists_completion_of_core_satisfying_laws
import Theorems.hex_4d.hex_85.Thm_GlobalTheory_ThetaNeZero_thNe0_of_lawsM
import Theorems.hex_cd.hex_d3.Thm_GlobalTheory_harmonicValue_chart_independent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin
namespace GlobalTheory.FinalJoin
theorem _root_.solution : ∀ (D : D7) (C : Core D), LawsCore C → (∀ j, 1 ≤ (C.Q.Dw j).p + (C.Q.Dw j).q) → OKPsi D → ∃ T : Top D, LawsP T ∧ T.toCore = C := by
  intro D C hC hpq hK
  exact GlobalTheory.Member.exists_completion_of_core_satisfying_laws GlobalTheory.harmonicValue_chart_independent D C hC hpq (hK C.Q hC.pins) (fun j hj inst nab hn =>
    ⟨thInCusp_of_laws D C hC.toLawsM j hj inst nab hn,
      fun _ => GlobalTheory.ThetaNeZero.thNe0_of_lawsM GlobalTheory.harmonicValue_chart_independent D C hC.toLawsM j hj inst nab hn⟩)
end GlobalTheory.FinalJoin
