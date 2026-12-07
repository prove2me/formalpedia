-- Prove2me | solution 1 for PositivityTheory.RgDs.dsExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:17.675496+00:00
-- url     : https://prove2.me/submissions/69dd2298-ab3a-4109-bb23-b7d352737f34

import Definitions.hex_78.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_InConeRefl
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
import Definitions.hex_06.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_Development
import Theorems.hex_83.hex_11.Thm_PositivityTheory_RgDs_model_of
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.RgDs
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgDs
theorem _root_.solution (hL : ExplicitFunctionSquareIntegrable) (hK : Key) (hH : Hilb) : GlobalTheory.Dec.DSExists := by
  intro n ε lam hl
  obtain ⟨H, _, _, σ, h, -⟩ := model_of hL hK hH ε lam hl
  exact ⟨H, _, _, σ, h⟩
end PositivityTheory.RgDs
