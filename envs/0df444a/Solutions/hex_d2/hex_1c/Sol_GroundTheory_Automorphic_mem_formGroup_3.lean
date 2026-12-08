-- Prove2me | solution 3 for GroundTheory.Automorphic.mem_formGroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:27.459335+00:00
-- url     : https://prove2.me/submissions/2355d7e3-36ce-4309-a6b0-8d95570dea31

import Mathlib
import Definitions.hex_98.hex_5a.Def_GroundTheory_AutomorphicForms_RealGroupsLie
import Definitions.hex_85.hex_17.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open NormedSpace Set
set_option linter.unusedSectionVars false
noncomputable section
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄] [FiniteDimensional ℝ 𝔄]
  (σ : 𝔄 →ₗ[ℝ] 𝔄) (hσ1 : σ 1 = 1) (hσ : ∀ x y, σ (x * y) = σ y * σ x) (J : 𝔄ˣ)
theorem solution {g : 𝔄ˣ} : g ∈ formGroup σ hσ1 hσ J ↔ σ g * J * g = J := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold formGroup; first | tauto | simp_all | grind | aesop)
