-- Prove2me | solution 1 for GlobalTheory.ShiftBasis.iotaMulti_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:06.803586+00:00
-- url     : https://prove2.me/submissions/c6e2f012-fd9b-42e1-8461-c7832d065194

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ShiftBasis
variable (C : Type) [Field C]
namespace GlobalTheory.ShiftBasis
theorem _root_.solution {M : Type} [AddCommGroup M] [Module C M] (N : ℕ) (x : Fin N → M)
    (c : Matrix (Fin N) (Fin N) C) :
    exteriorPower.ιMulti C N (fun i => ∑ j, c i j • x j) = c.det • exteriorPower.ιMulti C N x := by
  set f := (exteriorPower.ιMulti C N (M := M)).compLinearMap (Fintype.linearCombination C x)
  have h3 : f (fun i => c i) = exteriorPower.ιMulti C N (fun i => ∑ j, c i j • x j) := by
    simp only [f, AlternatingMap.compLinearMap_apply, Fintype.linearCombination_apply]
  have h4 : f (Pi.basisFun C (Fin N)) = exteriorPower.ιMulti C N x := by
    simp only [f, AlternatingMap.compLinearMap_apply]
    congr 1; funext i
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  have key : ∀ ψ : Module.Dual C (⋀[C]^N M), ψ (f (fun i => c i)) =
      ψ (c.det • f (Pi.basisFun C (Fin N))) := by
    intro ψ
    have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun C (Fin N)) (ψ.compAlternatingMap f)
    have := congrArg (fun g => g (fun i => c i)) h
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul,
      Pi.basisFun_det_apply] at this
    rw [this, map_smul, smul_eq_mul, mul_comm]
    rfl
  have : f (fun i => c i) - c.det • f (Pi.basisFun C (Fin N)) = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff C]
    intro ψ; rw [map_sub, key, sub_self]
  rw [← h3, ← h4]
  exact sub_eq_zero.mp this
end GlobalTheory.ShiftBasis
