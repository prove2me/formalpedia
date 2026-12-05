-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.selfDual_lattice_coords_smul_ringOfIntegers_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:40:28.335303+00:00
-- url     : https://prove2.me/submissions/2f9b5d9e-a778-4c9c-a9ec-54e9c2253e60

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {D : D7}
theorem solution (V : HSp D) (y : 𝓞 D.host.E) (x : Fin V.rank → D.host.E) (hx : x ∈ L0c D V) :
    (fun i => (y : D.host.E) * x i) ∈ L0c D V := by
  show ∑ i, ((y : D.host.E) * x i) • V.frame i ∈ V.L0
  have hx' : ∑ i, x i • V.frame i ∈ V.L0 := hx
  have h := V.L0.smul_mem y hx'
  have e : ∑ i, ((y : D.host.E) * x i) • V.frame i = y • ∑ i, x i • V.frame i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul]
    exact algebraMap_smul D.host.E y (x i • V.frame i)
  rw [e]
  exact h
