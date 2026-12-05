-- Prove2me | solution 1 for GlobalTheory.SplitHomBound.rdA_pairA_tmul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:40:23.684234+00:00
-- url     : https://prove2.me/submissions/0dbee7ce-2f64-4c55-b933-0fa044ddfbf2

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_61.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceColumnMemCompletedLatticeIffFrameIntegStatement
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPartMemCompletedSelfDualLatticeIffSplitPlaceStatement
import Definitions.hex_b2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHomLatticeEntriesBoundedByIdealValuati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SplitHomBound
variable {D : D7}
theorem solution {v : FinPl D} (φ : SplitProj D v) (α : Af D.host.F) (m : D.host.E) :
    rdA φ (pairA D.host.F 0 α ⊗ₜ[D.host.F] m) = evalV D.host.F v α * rdQ φ m := by
  simp only [rdA, rdQ, GlobalTheory.AdelicU.compFin, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hev : GlobalTheory.AdelicU.evFin D.host.F v (pairA D.host.F 0 α) = evalV D.host.F v α := by
    simp only [GlobalTheory.AdelicU.evFin, pairA, sndA, ]
    rfl
  have hsm : (evalV D.host.F v α ⊗ₜ[D.host.F] m : Fv D.host.F v ⊗[D.host.F] D.host.E) =
      evalV D.host.F v α • ((1 : Fv D.host.F v) ⊗ₜ[D.host.F] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hev, hsm, map_smul, smul_eq_mul]
