-- Prove2me | solution 1 for GlobalTheory.GreenBridge.root_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:11:58.501907+00:00
-- url     : https://prove2.me/submissions/3ffc753c-55e6-4e68-8d37-4086b8b85261

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_13.hex_c8.Thm_GlobalTheory_GreenExists_pow_eq_self_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P) {x : Fbar g} (hx : aeval x P = 0) :
    x ^ (g ^ d - 1) = 1 := by
  have h1 := (GlobalTheory.GreenExists.pow_eq_self_iff hP.2.1 hx d).2 (by rw [hP.2.2.2])
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hP.2.2.1 (by rwa [← coeff_zero_eq_aeval_zero', map_eq_zero] at hx)
  have e : g ^ d = g ^ d - 1 + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ hg.out.pos)).symm
  rw [e, pow_succ] at h1
  exact mul_right_cancel₀ hx0 (h1.trans (one_mul _).symm)
end GlobalTheory.GreenBridge
