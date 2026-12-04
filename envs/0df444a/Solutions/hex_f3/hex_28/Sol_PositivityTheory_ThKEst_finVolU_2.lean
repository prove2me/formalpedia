-- Prove2me | solution 2 for PositivityTheory.ThKEst.finVolU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:51:15.318664+00:00
-- url     : https://prove2.me/submissions/bcef65a8-9bab-4d79-8b8f-67c71d04dada

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_9c.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolume
import Definitions.hex_e5.hex_6e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FundamentalDomainFiniteVolume
import Theorems.hex_5e.hex_65.Thm_PositivityTheory_ThKEst_fv_exists_herm
import Theorems.hex_4e.hex_bf.Thm_PositivityTheory_ThKEst_fv_HR_eq
import Theorems.hex_ce.hex_b7.Thm_PositivityTheory_ThKEst_fundamental_domain_finite_volume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution : FinVolU := by
  intro F E _ _ _ _ _ σ hσ n J hJ
  obtain ⟨c, hc, h⟩ := fv_exists_herm hσ hJ
  exact fundamental_domain_finite_volume hσ _ h _ (fv_HR_eq J hc)
end PositivityTheory.ThKEst
