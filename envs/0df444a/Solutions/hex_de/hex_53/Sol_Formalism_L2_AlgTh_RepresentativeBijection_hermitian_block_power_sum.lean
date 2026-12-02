-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.hermitian_block_power_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:50:16.087912+00:00
-- url     : https://prove2.me/submissions/36c34ef2-1337-4711-8df5-0e497c5abeec

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_7e.hex_bb.Thm_Formalism_L2_AlgTh_RepresentativeBijection_matH_hPow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
namespace RepresentativeBijection
section Reps
variable {V : Type} [AddCommGroup V]
end Reps
private theorem sum_ite_eq_fst {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (a : α)
    (f : α × β → ℂ) : ∑ w : α × β, (if a = w.1 then f w else 0) = ∑ k, f (a, k) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp
private theorem matH_blk4 {N : Type} [Fintype N] (g : Matrix N N ℂ) (u v : Fin 4 × N → ℂ) :
    matH (blk4 g) u v = ∑ a, matH g (slice a u) (slice a v) := by
  simp only [matH, LinearMap.mk₂'ₛₗ_apply, blk4, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq_fst]
  rw [Fintype.sum_prod_type]
  rfl
section Slices
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
end Slices
section Std
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] [DecidableEq M] [DecidableEq M'] (e : M' ≃ M × I)
end Std
section Pow
variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I]
end Pow
end RepresentativeBijection
open RepresentativeBijection
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I]
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution (h : Matrix n n ℂ) (x y : Fin 4 × (n × I) → ℂ) :
    matH (blk4 (hPow I h)) x y = ∑ i, matH (blk4 h) (sl (eP n I) i x) (sl (eP n I) i y) := by
  rw [matH_blk4]
  simp only [matH_hPow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matH_blk4]
  rfl
end Formalism.L2.AlgTh.RepresentativeBijection
