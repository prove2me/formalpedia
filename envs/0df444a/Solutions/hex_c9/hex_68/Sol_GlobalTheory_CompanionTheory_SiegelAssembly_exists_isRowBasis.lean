-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelAssembly.exists_isRowBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:53.118025+00:00
-- url     : https://prove2.me/submissions/38528ede-d6f4-479c-a1aa-196c611e525b

import Mathlib
import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
import Definitions.hex_ed.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsThetaIntLtTopOfEqZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelAssembly
namespace GlobalTheory.CompanionTheory.SiegelAssembly
theorem _root_.solution {D : D7} {n : ℕ} (U : Submodule D.host.E (Fin n → D.host.E)) :
    ∃ c, IsRowBasis U c := by
  refine ⟨fun i => ((Module.finBasis D.host.E U i : U) : Fin n → D.host.E), ?_, ?_⟩
  · exact (Module.finBasis D.host.E U).linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  · have : Set.range (fun i => ((Module.finBasis D.host.E U i : U) : Fin n → D.host.E)) =
        U.subtype '' Set.range (Module.finBasis D.host.E U) := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, (Module.finBasis D.host.E U).span_eq, Submodule.map_subtype_top]
end GlobalTheory.CompanionTheory.SiegelAssembly
