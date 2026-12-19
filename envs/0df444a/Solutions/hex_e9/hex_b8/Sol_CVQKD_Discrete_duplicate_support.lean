-- Prove2me | solution 1 for CVQKD.Discrete.duplicate_support
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:33.923608+00:00
-- url     : https://prove2.me/submissions/a53f688a-ced0-435b-b652-a4ee2b7e5b2b

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_f4.hex_cb.Thm_CVQKD_Discrete_fiber_supported
import Theorems.hex_e2.hex_a4.Thm_CVQKD_Discrete_unit_support

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

private theorem fiber_vanish {K : ℕ} (v : PhysicalSpace n) (hv : abPhotonCutoff n K v = v)
    (d : Occupation (ABModes n)) (hd : K < d.degree) :
    physicalEveEquiv n v d = 0 := by
  apply lp.ext
  funext e
  have he := congrArg (fun x : PhysicalSpace n => x (pairedOccupation n d e)) hv
  simp only [abPhotonCutoff,occupationProjection_apply,pairedOccupation_abDegree,
    if_neg hd.not_ge] at he
  rw [physicalEveEquiv_apply,← he]
  rfl
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution (hn : 0 < n) {K L : ℕ} (v : PhysicalSpace n)
    (hv : abPhotonCutoff n K v = v) (hw : copyPhotonCutoff n K v = v)
    (a m : ℕ) (hL : K + m ≤ L) :
    physicalPhotonCutoff n (2*L) (duplicate n m a v) = duplicate n m a v := by
  apply lp.ext
  funext x
  rw [physicalPhotonCutoff,occupationProjection_apply]
  split_ifs with h
  · rfl
  obtain ⟨⟨d,e⟩,rfl⟩ := (pairedOccupationEquiv n).surjective x
  rw [pairedOccupationEquiv_apply,← ab_add_copy_degree,pairedOccupation_abDegree,
    pairedOccupation_copyDegree] at h
  rw [pairedOccupationEquiv_apply,← physicalEveEquiv_apply,duplicate_map,copyUnit,fiberMap_apply]
  by_cases hd : K < d.degree
  · rw [fiber_vanish v hv d hd,map_zero]
    rfl
  have he := congrArg (fun z : CanonicalCopy n => z e)
    (unit_support hn K a m _ (fiber_supported v hw d))
  simp only [photons,occupationProjection_apply,if_neg (by omega : ¬ e.degree ≤ K+2*m)] at he
  exact he
