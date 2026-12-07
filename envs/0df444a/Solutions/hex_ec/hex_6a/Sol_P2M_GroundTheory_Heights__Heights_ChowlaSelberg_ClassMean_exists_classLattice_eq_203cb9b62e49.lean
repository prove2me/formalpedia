-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_classLattice_eq_203cb9b62e49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:10.014967+00:00
-- url     : https://prove2.me/submissions/005d446f-0164-401a-a5b4-b2de928fe39a

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
import Theorems.hex_d6.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_eq_scaleLattice_1b0876c273b7
import Theorems.hex_34.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_isTotallyComplex_230b626d22e3
import Theorems.hex_1b.hex_c7.Thm_GroundTheory_Global_Elliptic_lattice_idealPeriodPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
theorem _root_.solution (S : PrimeDiscriminant K) (σ : K →+* ℂ) (C : ClassGroup (𝓞 K)) :
    ∃ (τ : ℍ) (c : ℂ), c ≠ 0 ∧ classLattice σ C = scaleLattice c (latticeOfTau τ).lattice := by
  have := isTotallyComplex S
  have hK : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have e : classLattice σ C =
      (idealPeriodPair σ hK (FractionalIdeal.mk0 K (classRep C))).lattice := by
    rw [lattice_idealPeriodPair]; rfl
  rw [e]; exact exists_eq_scaleLattice _
end GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
