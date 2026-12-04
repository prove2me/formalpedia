-- Prove2me | solution 1 for GlobalTheory.T.mk_sum_hsymm_mul_prod_one_sub_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:04.234186+00:00
-- url     : https://prove2.me/submissions/ac53bee1-778c-49b2-b3e5-13f9b3047b99

import Mathlib
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSub
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSubStatement
import Theorems.hex_c7.hex_7c.Thm_GlobalTheory_JSW_mk_sum_prod_hsymm_mul_prod_one_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m n : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (T : ℂ),
    PowerSeries.mk (fun d => T ^ d * ∑ k ∈ Finset.Nat.antidiagonalTuple m d,
        ∏ j, MvPolynomial.eval₂ (Int.castRingHom ℂ) α (MvPolynomial.hsymm (Fin n) ℤ (k j)) * β j ^ (k j)) *
      ∏ p : Fin n × Fin m, (1 - PowerSeries.C (α p.1 * β p.2 * T) * PowerSeries.X) = 1 := by
  first | exact @GlobalTheory.JSW.mk_sum_prod_hsymm_mul_prod_one_sub | exact GlobalTheory.JSW.mk_sum_prod_hsymm_mul_prod_one_sub | (intros; apply GlobalTheory.JSW.mk_sum_prod_hsymm_mul_prod_one_sub <;> assumption)
end _root_.GlobalTheory.T
