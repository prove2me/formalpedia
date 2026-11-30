-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.coef_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:53:06.808031+00:00
-- url     : https://prove2.me/submissions/1b1a0ee4-7caa-4a57-a768-5ede5bb939ad

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_a0.hex_6b.Thm_LateralTheory_DivDb_RepPf_coef_zero
import Theorems.hex_98.hex_cd.Thm_LateralTheory_DivDb_RepPf_coef_spec
import Theorems.hex_71.hex_2f.Thm_LateralTheory_DivDb_RepPf_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable (p : Fin n → Mat C N) (E : Fin n → Fin n → Mat C N)
variable {p E}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) {a b : Mat C N}
    (ha : a ∈ R) (hb : b ∈ R) (i k : Fin n) :
    coef p E (a * b) i k = ∑ j, coef p E a i j * coef p E b j k := by
  by_cases hik : E i k = 0
  · rw [coef_zero p E hik]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : E i j = 0
    · rw [coef_zero p E hij, zero_mul]
    by_cases hjk : E j k = 0
    · rw [coef_zero p E hjk, mul_zero]
    exact absurd hik (hM.2.2.2.2.1 i j k hij hjk).2
  · apply smul_left_injective C hik
    simp only
    rw [← coef_spec hM (R.mul_mem ha hb), expand hp, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coef_spec hM ha, coef_spec hM hb, smul_mul_smul_comm]
    by_cases hij : E i j = 0
    · simp [hij, coef_zero p E hij]
    by_cases hjk : E j k = 0
    · simp [hjk, coef_zero p E hjk]
    rw [(hM.2.2.2.2.1 i j k hij hjk).1]
end LateralTheory.DivDb.RepPf
