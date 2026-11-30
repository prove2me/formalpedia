-- Prove2me | Theorems.hex_3c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isCompact_coreStabilizer_613bf9f106de
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isCompact_coreStabilizer_613bf9f106de
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:52.101269+00:00
-- url     : https://prove2.me/theorems/3cd44905-33ea-579b-8812-b28178d2bd98
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is Compact core Stabilizer 613bf9f106de: P2 M Ground Theory Heights  Heights Finite Covolume is Compact core Stabilizer 613bf9f106de
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is Compact core Stabilizer 613bf9f106de construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is Compact core Stabilizer 613bf9f106de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L208-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L208-L250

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
variable (H)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isCompact_coreStabilizer_613bf9f106de (hH : IsUnit H.det) :
    IsCompact (coreStabilizer b H : Set (unitaryPoints K E H (FinAdele K))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isCompact_coreStabilizer» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isCompact_coreStabilizer_613bf9f106de
