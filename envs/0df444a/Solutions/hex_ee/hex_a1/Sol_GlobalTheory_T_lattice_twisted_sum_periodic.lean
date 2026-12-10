-- Prove2me | solution 1 for GlobalTheory.T.lattice_twisted_sum_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:40.77265+00:00
-- url     : https://prove2.me/submissions/e90e0e7c-e7a2-42b8-b8b2-0d98ef8d3278

import Mathlib
import Definitions.hex_c7.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeTwistedSumPeriodic
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_cf.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeTwistedSumPeriodicStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a8.hex_32.Thm_GlobalTheory_CompanionTheory_FJE_ap_periodic_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {ρ p : ℕ} (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ → ∀ (b₀ : HermE D ρ) (Φ φ : Mx D ρ p → ℂ) (ξ₁ ξ₂ : Matrix (Fin ρ) (Fin p) D.host.E) (v : Mx D ρ p × Mx D ρ p), GlobalTheory.CompanionTheory.FJE.Ap ψ b₀ Φ φ (v + (GlobalTheory.CompanionTheory.FJE.rt ξ₁, GlobalTheory.CompanionTheory.FJE.rt ξ₂)) = GlobalTheory.CompanionTheory.FJE.Ap ψ b₀ Φ φ v := by
  first | exact @GlobalTheory.CompanionTheory.FJE.ap_periodic_all | exact GlobalTheory.CompanionTheory.FJE.ap_periodic_all | (intros; apply GlobalTheory.CompanionTheory.FJE.ap_periodic_all <;> assumption)
end _root_.GlobalTheory.T
