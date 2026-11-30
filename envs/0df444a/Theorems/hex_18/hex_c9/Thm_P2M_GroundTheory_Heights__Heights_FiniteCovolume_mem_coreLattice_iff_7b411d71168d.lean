-- Prove2me | Theorems.hex_18.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_iff_7b411d71168d
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_iff_7b411d71168d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:26.320099+00:00
-- url     : https://prove2.me/theorems/18c9eabd-06ab-5603-ae5a-c1fc47756715
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume mem core Lattice iff 7b411d71168d: P2 M Ground Theory Heights  Heights Finite Covolume mem core Lattice iff 7b411d71168d
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume mem core Lattice iff 7b411d71168d construction uses the P2 M Ground Theory Heights  Heights Finite Covolume mem core Lattice iff 7b411d71168d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L278-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L278-L287

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_iff_7b411d71168d {g : unitaryPoints K E H (FinAdele K)} {x : ι → K ⊗[K] E} :
    x ∈ coreLattice b H g ↔ ∀ β : 𝓞 E, ((1 : K) ⊗ₜ[K] (β : E)) • x ∈ adelicLattice b H g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«mem_coreLattice_iff» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_iff_7b411d71168d
