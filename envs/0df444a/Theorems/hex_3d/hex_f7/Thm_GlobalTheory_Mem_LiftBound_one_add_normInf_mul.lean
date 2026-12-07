-- Prove2me | Theorems.hex_3d.hex_f7.Thm_GlobalTheory_Mem_LiftBound_one_add_normInf_mul
-- name    : GlobalTheory.Mem.LiftBound.one_add_normInf_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:17.163796+00:00
-- url     : https://prove2.me/theorems/3df786d4-ab6f-5f4e-9692-7a07bd420dea
-- title:
--   Lift Bound: one add norm Inf mul
-- statement:
--   The Lift Bound construction uses the one add norm Inf mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilRepThetaFunctionPolynomialGrowthRealPoints.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilRepThetaFunctionPolynomialGrowthRealPoints.lean#L58-L63

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBoundStatement
import Definitions.hex_03.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakWeilRepEqUnitSmulOscillatorRealPointsStatement
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPoints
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftBound
variable {D : D7}

theorem GlobalTheory.Mem.LiftBound.one_add_normInf_mul (θ : InfF D) (V : HSp D) (g h : GA D V) :
    1 + normInf θ V (g * h) ≤ (1 + normInf θ V g) * (1 + normInf θ V h) := by sorry
