-- Prove2me | solution 3 for GlobalTheory.TensorDecomp.mu_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:21:40.298955+00:00
-- url     : https://prove2.me/submissions/3da8a3ba-c753-4ded-aaaf-df8a48b6eac6

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  {a : ∀ i, G i → Module.End ℂ W} (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g)
  {w₀ : W} (s : ∀ i, cyc a i w₀ →ₗ[ℂ] alg a i)
variable (hs : ∀ i y, (s i y : Module.End ℂ W) w₀ = y)
include hs
theorem solution (x : ∀ i, cyc a i w₀) : mu hc s hs x = prodAt hc s x Finset.univ w₀ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold prodAt; try unfold Finset.univ; first | rfl | simp_all | ring | omega | grind | aesop)
