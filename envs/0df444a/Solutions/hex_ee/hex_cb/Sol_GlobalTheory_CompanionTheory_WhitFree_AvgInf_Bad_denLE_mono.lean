-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.denLE_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:06:17.786974+00:00
-- url     : https://prove2.me/submissions/7181ee0c-0b8a-4d05-8fff-3ad90013b0ef

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
variable {V H : Type} [MeasurableSpace V] [MeasurableSpace H]
  {μ : Measure V} {ν : Measure H} {q : V → H}
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
theorem _root_.solution {S T : Set V} {C D : ℝ≥0∞} (hST : S ⊆ T) (hCD : C ≤ D)
    (h : DenLE μ ν q T C) : DenLE μ ν q S D := by
  intro Y hY
  calc μ (S ∩ q ⁻¹' Y) ≤ μ (T ∩ q ⁻¹' Y) := measure_mono (Set.inter_subset_inter_left _ hST)
    _ ≤ C * ν Y := h Y hY
    _ ≤ D * ν Y := by gcongr
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
