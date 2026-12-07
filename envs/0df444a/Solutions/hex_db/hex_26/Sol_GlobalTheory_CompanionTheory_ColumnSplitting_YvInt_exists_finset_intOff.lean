-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.YvInt.exists_finset_intOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:27.008191+00:00
-- url     : https://prove2.me/submissions/dea040a3-d441-4402-8488-0e5630acbc36

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureIntegralPointsNonzero
import Definitions.hex_09.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetIntOff
import Theorems.hex_12.hex_29.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_exists_intOff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.YvInt
variable {D : D7} {a b c : ℕ}
namespace GlobalTheory.CompanionTheory.ColumnSplitting.YvInt
theorem _root_.solution (x : Mx D a b) : ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → IntOff S x := by
  have hbad : {v : Pl D | ¬ ∀ i j, cv D v (x i j) ∈ intLoc D.host.F D.host.E v}.Finite :=
    GlobalTheory.CompanionTheory.ColumnSplitting.exists_intOff x
  refine ⟨hbad.toFinset, fun S hS v hv => ?_⟩
  by_contra hc
  exact hv (hS (hbad.mem_toFinset.2 hc))
end GlobalTheory.CompanionTheory.ColumnSplitting.YvInt
