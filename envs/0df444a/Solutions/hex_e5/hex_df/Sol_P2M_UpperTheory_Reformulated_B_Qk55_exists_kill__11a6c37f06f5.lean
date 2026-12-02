-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Qk55_exists_kill__11a6c37f06f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:58.276495+00:00
-- url     : https://prove2.me/submissions/01a01d75-3535-449d-923c-5dfa0b1cc3d3

import Mathlib
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsKill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qk55.exists_kill
theorem _root_.solution.{u_1} :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {H : Type u_1}
    [inst_1 : AddCommGroup H] [inst_2 : _root_.Module ℤ_[l] H] (h : H),
    (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] h = (0 : TensorProduct ℤ_[l] ℚ_[l] H) → ∃ (b : ℕ), l ^ b • h = (0 : H) := by
  intro l _ H _ _ h hh
  have h0 : TensorProduct.mk ℤ_[l] ℚ_[l] H 1 h = 0 := hh
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[l]) (TensorProduct.mk ℤ_[l] ℚ_[l] H 1)).1 h0
  have hs0 : (s : ℤ_[l]) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hs' : (s : ℤ_[l]) • h = 0 := hs
  refine ⟨(s : ℤ_[l]).valuation, ?_⟩
  rw [PadicInt.unitCoeff_spec hs0, mul_smul] at hs'
  have h2 : ((l : ℤ_[l]) ^ (s : ℤ_[l]).valuation) • h = 0 :=
    (IsUnit.smul_eq_zero (Units.isUnit _)).1 hs'
  rw [← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow]
  exact h2
end UpperTheory.Reformulated.B.Qk55.exists_kill
