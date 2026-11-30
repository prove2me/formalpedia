-- Prove2me | solution 1 for GlobalTheory.CenOrderIso.toLocal_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:52.161868+00:00
-- url     : https://prove2.me/submissions/489ef5fe-ca73-4ced-8bd6-aa68b800956b

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_66.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoin
import Theorems.hex_e5.hex_72.Thm_GlobalTheory_CenOrderIso_toLocal_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKInvGood
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CenOrderIso
namespace GlobalTheory.CenOrderIso
theorem _root_.solution (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (x : 𝓞 F ⊗[ℤ] ℤ_[ℓ]) :
    toLocal F ℓ x ∈ cenOrder ℓ F := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul c a =>
    rw [toLocal_tmul]
    have hc : (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (c : F) ∈ cenOrder ℓ F :=
      Algebra.subset_adjoin ⟨c, rfl⟩
    have : (a : ℚ_[ℓ]) ⊗ₜ[ℚ] (c : F) = a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (c : F)) := by
      rw [TensorProduct.smul_tmul']
      congr 1
      show (a : ℚ_[ℓ]) = a • (1 : ℚ_[ℓ])
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Subalgebra.smul_mem _ hc a
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
end GlobalTheory.CenOrderIso
