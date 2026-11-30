-- Prove2me | solution 1 for GroundTheory.Automorphic.stdVec_mem_stdLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:35.716679+00:00
-- url     : https://prove2.me/submissions/5df732aa-6f10-4ce9-bb1e-3bfa3756e5b7

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_8a.hex_06.Thm_GroundTheory_Automorphic_vecCoords_stdVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
omit [Algebra.IsQuadraticExtension K E] [Fintype ι] [Fintype κ]
namespace GroundTheory.Automorphic
theorem _root_.solution [DecidableEq κ] (a : ι × κ) :
    stdVec (FinAdele K) b a ∈ stdLattice ι (FinAdele K) b (intAdeles K) := by
  rw [mem_stdLattice_iff]
  intro c
  rw [vecCoords_stdVec]
  split_ifs
  · exact one_mem _
  · exact zero_mem _
end GroundTheory.Automorphic
