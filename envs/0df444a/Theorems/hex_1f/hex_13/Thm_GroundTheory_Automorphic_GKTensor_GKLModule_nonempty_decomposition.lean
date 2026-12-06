-- Prove2me | Theorems.hex_1f.hex_13.Thm_GroundTheory_Automorphic_GKTensor_GKLModule_nonempty_decomposition
-- name    : GroundTheory.Automorphic.GKTensor.GKLModule.nonempty_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:42.303324+00:00
-- url     : https://prove2.me/theorems/1f13a2f8-6138-5666-a8d8-3d721e90cd8c
-- title:
--   GKLModule: nonempty decomposition
-- statement:
--   The GKLModule construction uses the nonempty decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GKMain.lean#L88-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GKMain.lean#L88-L261

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_9f.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module RestrictedTensor CompactRep TensorProduct
open scoped TensorProduct
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
  [CompactSpace K]
open GroundTheory.Automorphic.GKTensor
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [T2Space L] [TotallyDisconnectedSpace L] {V : Type u} [AddCommGroup V] [Module ℂ V]
open GroundTheory.Automorphic.GKTensor.GKLModule
variable (Mx : GKLModule h K L V)
attribute [instance] Decomposition.instAddCommGroup₁ Decomposition.instModule₁
  Decomposition.instAddCommGroup₂ Decomposition.instModule₂
set_option maxHeartbeats 4000000

theorem GroundTheory.Automorphic.GKTensor.GKLModule.nonempty_decomposition (hirr : Mx.IsIrreducible) (hadm : Mx.IsAdmissible) :
    Nonempty (Mx.Decomposition) := by sorry
