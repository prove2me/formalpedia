-- Prove2me | Theorems.hex_3d.hex_78.Thm_GlobalTheory_Mem_LiftCmp_weil_eq_smul_osc
-- name    : GlobalTheory.Mem.LiftCmp.weil_eq_smul_osc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:48:43.065357+00:00
-- url     : https://prove2.me/theorems/3d785299-7a9e-5be1-899c-f197224c52d8
-- title:
--   Lift Cmp: weil eq smul osc
-- statement:
--   The Lift Cmp construction uses the weil eq smul osc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeakWeilRepEqUnitSmulOscillatorRealPoints.lean#L37-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeakWeilRepEqUnitSmulOscillatorRealPoints.lean#L37-L91

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaThetaFunctionsFromMatrixCoefficientsStatement
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_13.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakWeilRepEqUnitSmulOscillatorRealPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftCmp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory.RealWeil GlobalTheory.FockCompare GlobalTheory.OrientedHeis

theorem GlobalTheory.Mem.LiftCmp.weil_eq_smul_osc : ∀ (D : D7) (θ : InfF D) (σ : (D.what₂.Tau → ℂ) →+ AE D), GlobalTheory.FockCompare.Chart θ σ → ∀ (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), GlobalTheory.Ker.IsWeak ψ S T om → ∀ Ω : GA D S × GA D T → GlobalTheory.RealWeil.BB ψ S T → GlobalTheory.RealWeil.BB ψ S T, GlobalTheory.RealWeil.IsOsc (GlobalTheory.RealWeil.rhoV hψ σ S T) (fun p v => GlobalTheory.RealWeil.mM θ S T p *ᵥ v) Ω → ∀ g ∈ GinfC S, ∀ h ∈ GinfC T, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ F : GlobalTheory.RealWeil.BB ψ S T, IsThetaFunO ψ S T F.1 → om (g, h) F.1 = c • ((Ω (g, h) F).1 : WO S T → ℂ) := by sorry
