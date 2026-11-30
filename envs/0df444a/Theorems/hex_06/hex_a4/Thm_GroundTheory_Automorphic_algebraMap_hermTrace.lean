-- Prove2me | Theorems.hex_06.hex_a4.Thm_GroundTheory_Automorphic_algebraMap_hermTrace
-- name    : GroundTheory.Automorphic.algebraMap_hermTrace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:15.351633+00:00
-- url     : https://prove2.me/theorems/06a45f6b-44b3-5ec1-bcf4-e6853f7b7a11
-- title:
--   Automorphic: algebra Map herm Trace
-- statement:
--   The Automorphic construction uses the algebra Map herm Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L338-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L338-L341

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
omit [Fintype κ] [DecidableEq ι]

theorem GroundTheory.Automorphic.algebraMap_hermTrace (x y : ι → K ⊗[K] E) :
    algebraMap K (FinAdele K) (hermTrace K H K x y) =
      hermTrace K H (FinAdele K) (toFinAdele K E ι x) (toFinAdele K E ι y) := by sorry
