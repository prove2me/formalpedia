-- Prove2me | Theorems.hex_30.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isClosed_coreStabilizer_ed893f82f606
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isClosed_coreStabilizer_ed893f82f606
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:51.632303+00:00
-- url     : https://prove2.me/theorems/30766317-9304-5cdb-9f4b-6a127bd5a107
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is Closed core Stabilizer ed893f82f606: P2 M Ground Theory Heights  Heights Finite Covolume is Closed core Stabilizer ed893f82f606
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is Closed core Stabilizer ed893f82f606 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is Closed core Stabilizer ed893f82f606 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L193-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L193-L206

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isClosed_coreStabilizer_ed893f82f606 :
    IsClosed (coreStabilizer b H : Set (unitaryPoints K E H (FinAdele K))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isClosed_coreStabilizer» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isClosed_coreStabilizer_ed893f82f606
