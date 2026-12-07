-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJTwo.measurable_cellPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:47.576746+00:00
-- url     : https://prove2.me/submissions/24323b5c-4c72-4a30-b526-ff3fa10cf893

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_88.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
import Theorems.hex_5d.hex_3c.Thm_GlobalTheory_CompanionTheory_GJTwo_continuous_cellG
import Theorems.hex_68.hex_a9.Thm_GlobalTheory_CompanionTheory_GJTwo_isOpen_cellU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJTwo
theorem _root_.solution : Measurable (cellPsi : (Fin 2 → F) × F × F → GL (Fin 2) F) := by
  have hU : MeasurableSet (cellU F) := isOpen_cellU.measurableSet
  refine measurable_of_restrict_of_restrict_compl hU ?_ ?_
  · have he : (cellU F).domRestrict (cellPsi : _ → GL (Fin 2) F) = cellG := by
      funext p
      exact dif_pos p.2
    rw [he]
    exact continuous_cellG.measurable
  · have he : ((cellU F)ᶜ).domRestrict (cellPsi : _ → GL (Fin 2) F) = fun _ => 1 := by
      funext p
      exact dif_neg p.2
    rw [he]
    exact measurable_const
end GlobalTheory.CompanionTheory.GJTwo
