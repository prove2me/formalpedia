-- Prove2me | solution 1 for RMT.CenteredMatrixBilinearNet.log_signedDomain_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:47.747442+00:00
-- url     : https://prove2.me/submissions/78b44570-809c-4a61-802c-e31fa9613456

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_59.hex_77.Thm_RMT_CenteredMatrixBilinearNet_signedDomain_card_ge_two_of_pos
import Theorems.hex_92.hex_d5.Thm_RMT_CenteredMatrixBilinearNet_signedDomain_card_real_le_two_mul_seventeen_pow

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
namespace CenteredMatrixBilinearNet
theorem _root_.solution {m n : ℕ}
    (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n)))) :
    log (N.signedDomain.card : ℝ) ≤ 19 * (n : ℝ) := by
  have hsigned_ge2 := N.signedDomain_card_ge_two_of_pos hn
  have hcard_pos : 0 < (N.signedDomain.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hsigned_ge2)
  have hcard_le := N.signedDomain_card_real_le_two_mul_seventeen_pow hn hN_domain
  have hn_ge1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    log (N.signedDomain.card : ℝ)
        ≤ log (2 * (17 : ℝ) ^ n) := log_le_log hcard_pos hcard_le
    _ = log (2 : ℝ) + log ((17 : ℝ) ^ n) := by
          rw [log_mul (by norm_num : (2 : ℝ) ≠ 0)
            (pow_ne_zero n (by norm_num : (17 : ℝ) ≠ 0))]
    _ = log (2 : ℝ) + (n : ℝ) * log (17 : ℝ) := by rw [log_pow]
    _ ≤ 2 + (n : ℝ) * 17 := by
          exact add_le_add (log_two_lt_d9.le.trans (by norm_num))
            (mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0 : ℝ) ≤ 17))
              (Nat.cast_nonneg n))
    _ ≤ 19 * (n : ℝ) := by nlinarith
end CenteredMatrixBilinearNet
end RMT
