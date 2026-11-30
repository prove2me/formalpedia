-- Prove2me | solution 1 for UpperTheory.V.CA.gma_kills
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:36:31.262485+00:00
-- url     : https://prove2.me/submissions/afeb298a-feae-4911-ae47-1f7f11ddff0a

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_66.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DCorner
import Definitions.hex_e6.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DComm
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_cf.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GmaKills
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_90.hex_ff.Thm_UpperTheory_V_CA_d_comm
import Theorems.hex_41.hex_02.Thm_UpperTheory_V_CA_d_corner
import Theorems.hex_ec.hex_83.Thm_UpperTheory_V_CA_d_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
namespace UpperTheory.V.CA
theorem _root_.solution :
    ∀ {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E) (e : Fin n → E), 1 ≤ n → IsGMA D e → ∀ x, x ∈ D.ker ↔ ∀ y, D.tr (y * x) = 0 := by
  intro n A E _ _ _ D e hn hG x
  refine ⟨fun hx y => (d_ker D x).2.2 hx y 1 le_rfl hn, fun hx => ?_⟩
  have hj : ∀ j, x * e j ∈ D.ker := by
    intro j
    refine (d_ker D _).1.2 fun S _ _ h => ?_
    have hz : ∀ y, e j * (y * x) * e j = 0 := fun y => by
      rw [(d_corner D (e j) hG.ch (hG.idem.idem j) (hG.rank j) hn).1, ← mul_assoc, hx, zero_smul]
    have h0 : ∀ w : S ⊗[A] E, ((1 : S) ⊗ₜ[A] e j) * (w * ((1 : S) ⊗ₜ[A] (x * e j))) = 0 := by
      intro w
      induction w with
      | zero => simp
      | tmul s y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc y,
          ← mul_assoc (e j), hz, tmul_zero]
      | add a b ha hb => rw [add_mul, mul_add, ha, hb, add_zero]
    have h1 : h * ((1 : S) ⊗ₜ[A] (x * e j)) = (h * ((1 : S) ⊗ₜ[A] (x * e j))) * ((1 : S) ⊗ₜ[A] e j) := by
      rw [mul_assoc h, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc x, (hG.idem.idem j).eq, one_mul]
    rw [h1, d_comm, h0, add_zero, map_one]
  have : x = ∑ j, x * e j := by rw [← Finset.mul_sum, hG.idem.complete, mul_one]
  rw [this]
  exact sum_mem fun j _ => hj j
end UpperTheory.V.CA
