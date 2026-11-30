-- Prove2me | solution 1 for UpperTheory.TP.RP.tprodNe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:33:26.925055+00:00
-- url     : https://prove2.me/submissions/96c7dfab-ac7d-41bf-b2a6-7b1602044a0f

import Mathlib
import Definitions.hex_1d.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_TprodNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace UpperTheory.TP.RP
theorem _root_.solution :
    ∀ {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (f : ∀ i, V i), (∀ i, f i ≠ 0) → PiTensorProduct.tprod ℂ f ≠ 0 := by
  intro ι _ V _ _ f hf h
  have hex : ∀ i, ∃ l : Module.Dual ℂ (V i), l (f i) ≠ 0 := fun i => by
    by_contra hc
    push_neg at hc
    exact hf i ((Module.forall_dual_apply_eq_zero_iff ℂ (f i)).1 hc)
  choose l hl using hex
  have h0 := congrArg
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap l)) h
  rw [PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply] at h0
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
  exact hl i hi
end UpperTheory.TP.RP
