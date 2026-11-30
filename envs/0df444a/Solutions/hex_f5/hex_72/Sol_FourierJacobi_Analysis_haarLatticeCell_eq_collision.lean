-- Prove2me | solution 1 for FourierJacobi.Analysis.haarLatticeCell_eq_collision
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:45:43.010181+00:00
-- url     : https://prove2.me/submissions/bd0b0f7e-71e2-4282-904b-25cf21de63b4

import Definitions.hex_c0.hex_b0.Def_FourierJacobi_Analysis_HaarLatticePartition
import Definitions.hex_7e.hex_33.Def_FourierJacobi_Measure_JointCollision
import Definitions.hex_e6.hex_40.Def_FourierJacobi_Analysis_HaarCellMass
import Theorems.hex_f4.hex_90.Thm_FourierJacobi_Analysis_coreCentral_one
import Theorems.hex_23.hex_02.Thm_FourierJacobi_Analysis_coreCentral_two
import Theorems.hex_b7.hex_a2.Thm_FourierJacobi_Analysis_coreCentral_zero
import Theorems.hex_92.hex_4d.Thm_FourierJacobi_Analysis_coreScaleExponent_coe
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_7d.hex_f5.Thm_FourierJacobi_Analysis_masterTerm_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
import Theorems.hex_71.hex_f0.Thm_FourierJacobi_Valuations_actualEntryInteger_coe
import Theorems.hex_d8.hex_52.Thm_FourierJacobi_Valuations_actualMinorInteger_coe
import Theorems.hex_6f.hex_25.Thm_FourierJacobi_Valuations_localFieldValuation_zero
attribute [local simp] FourierJacobi.Analysis.coreCentral_one
attribute [local simp] FourierJacobi.Analysis.coreCentral_two
attribute [local simp] FourierJacobi.Analysis.coreCentral_zero
attribute [local simp] FourierJacobi.Analysis.coreScaleExponent_coe
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.masterTerm_zero
attribute [local simp] FourierJacobi.Analysis.shellMonomial_zero
attribute [local simp] FourierJacobi.Valuations.actualEntryInteger_coe
attribute [local simp] FourierJacobi.Valuations.actualMinorInteger_coe
attribute [local simp] FourierJacobi.Valuations.localFieldValuation_zero



set_option autoImplicit false
noncomputable section
open MeasureTheory
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Measure FourierJacobi.Valuations
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
namespace FourierJacobi.Analysis
theorem _root_.solution (r : ℤ) (z : K) (k j h : ℤ) (c : ℕ)
    (he : ¬(r = 0 ∨ 2 * h ≠ j - r)) :
    haarLatticeCell K r z (k,j,h,c) =
      unitValuationShell K k ×ˢ sourceJointCollisionDepth K z j h c := by
  ext p
  simp only [haarLatticeCell, unitValuationShell, sourceJointCollisionDepth,
    Set.mem_ofPred_eq, Set.mem_prod, he, if_false]
end FourierJacobi.Analysis
