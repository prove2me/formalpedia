-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ResMu.ufil_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:34.341489+00:00
-- url     : https://prove2.me/submissions/acfa78bd-73f8-4fdb-8b28-8106a1024dcb

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_41.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
import Theorems.hex_21.hex_16.Thm_GlobalTheory_Grow_ModGrowth_of_le
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_Grow_RapidDec_of_le
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ResMu
open Set GlobalTheory.Eis
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.ResMu
theorem _root_.solution (p : ℕ) : ((ufil p : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓝[>] ((p : ℝ) / 2) := by
  unfold ufil
  exact Ultrafilter.of_le _
end GlobalTheory.CompanionTheory.ResMu
