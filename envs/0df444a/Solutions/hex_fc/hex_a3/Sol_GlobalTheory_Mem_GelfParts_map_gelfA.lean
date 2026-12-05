-- Prove2me | solution 1 for GlobalTheory.Mem.GelfParts.map_gelfA
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:15:46.699622+00:00
-- url     : https://prove2.me/submissions/5ecfa16b-08f9-4402-8024-a8c18653098f

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_76.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotientStatement
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecaying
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GelfParts
open GlobalTheory.SmoothForms MulOpposite
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
theorem solution {B : Type} [Ring B] (f : A →+* B) (E : Fin n → Fin n → A) (k : ℕ) :
    f (gelfA E k) = gelfA (fun a b => f (E a b)) k := by
  simp only [gelfA, map_sum, map_list_prod, List.map_ofFn, Function.comp_def]
