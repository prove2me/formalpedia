-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PullSch.injective_mulR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:35:44.729492+00:00
-- url     : https://prove2.me/submissions/20d1571a-eeeb-4738-a139-04b18cd4846a

import Mathlib
import Definitions.hex_09.hex_5e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PullSchLI
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpace
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_e8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzLinearIndependent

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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PullSch
namespace GlobalTheory.CompanionTheory.PullSch
theorem _root_.solution (D : D7) (m : ℕ) {r n : ℕ} (C : Mx D r n) (Dm : Mx D n r) (hCD : C * Dm = 1) :
    Function.Injective (mulR D m C) := fun a b h => by
  have h' : a * C * Dm = b * C * Dm := congrArg (· * Dm) h
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, hCD, Matrix.mul_one, Matrix.mul_one] at h'
end GlobalTheory.CompanionTheory.PullSch
