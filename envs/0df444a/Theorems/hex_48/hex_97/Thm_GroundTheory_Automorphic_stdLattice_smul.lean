-- Prove2me | Theorems.hex_48.hex_97.Thm_GroundTheory_Automorphic_stdLattice_smul
-- name    : GroundTheory.Automorphic.stdLattice_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:26.043244+00:00
-- url     : https://prove2.me/theorems/4897d730-7cd9-5c1a-9755-f38dd3c50fca
-- title:
--   Automorphic: std Lattice smul
-- statement:
--   The Automorphic construction uses the std Lattice smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L191-L196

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
variable (H : Matrix ι ι E)
omit [Algebra.IsQuadraticExtension K E] [DecidableEq ι] [Fintype ι] [Fintype κ]

theorem GroundTheory.Automorphic.stdLattice_smul {x : ι → FinAdele K ⊗[K] E} (hx : x ∈ stdLattice ι (FinAdele K) b (intAdeles K))
    {c : FinAdele K} (hc : c ∈ intAdeles K) : c • x ∈ stdLattice ι (FinAdele K) b (intAdeles K) := by sorry
