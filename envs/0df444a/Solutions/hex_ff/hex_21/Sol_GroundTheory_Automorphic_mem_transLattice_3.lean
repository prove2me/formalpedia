-- Prove2me | solution 3 for GroundTheory.Automorphic.mem_transLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:10:34.624512+00:00
-- url     : https://prove2.me/submissions/00ddf6ba-ff8c-4c3a-88a3-e1d4087a70a5

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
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
variable {H : Matrix ι ι E} {b}
omit [Fintype κ]
theorem solution {g : unitaryPoints K E H (FinAdele K)} {z : ι → FinAdele K ⊗[K] E} :
    z ∈ transLattice b H g ↔ unitaryMat g⁻¹ *ᵥ z ∈ stdLattice ι (FinAdele K) b (intAdeles K) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold transLattice; try unfold unitaryMat; try unfold stdLattice; first | tauto | simp_all | grind | aesop)
