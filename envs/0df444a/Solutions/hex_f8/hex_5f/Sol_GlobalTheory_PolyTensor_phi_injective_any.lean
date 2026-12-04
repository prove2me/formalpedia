-- Prove2me | solution 1 for GlobalTheory.PolyTensor.phi_injective_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:52:59.654434+00:00
-- url     : https://prove2.me/submissions/c8270165-8621-48fe-977c-7f80562223e5

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_66.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixAdjoinTensorUnramifiedToMatrixInjective
import Theorems.hex_a8.hex_72.Thm_GlobalTheory_PolyTensor_entries_injective
import Theorems.hex_ba.hex_b9.Thm_GlobalTheory_PolyTensor_eq_zero_of_proj
import Theorems.hex_48.hex_f0.Thm_GlobalTheory_PolyTensor_phi_apply_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolyTensor
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
  (γ : Matrix (Fin n) (Fin n) K) (r : ℕ)
namespace GlobalTheory.PolyTensor
theorem _root_.solution : Function.Injective (phi p K n γ r) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hinj : Function.Injective ((entries p K n γ).rTensor (Qr p r)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (entries_injective p K n γ)
  apply hinj
  rw [map_zero]
  apply eq_zero_of_proj
  intro ij
  rw [← LinearMap.rTensor_comp_apply, ← phi_apply_entry, hx]
  rfl
end GlobalTheory.PolyTensor
