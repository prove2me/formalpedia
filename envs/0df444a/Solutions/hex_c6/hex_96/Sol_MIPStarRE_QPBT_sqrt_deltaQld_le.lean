-- Prove2me | solution 1 for MIPStarRE.QPBT.sqrt_deltaQld_le
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T22:08:28.242004+00:00
-- url     : https://prove2.me/submissions/19696ad4-1ce5-4c44-b8b1-01b7014d2036

-- Generated proof for MIPStarRE.QPBT.sqrt_deltaQld_le.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Definitions.hex_58.hex_a3.Def_QPBT_QPBT_Test_SoundnessDefs
import Mathlib

namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/-!
# Square roots of the Pauli soundness error

The state-extraction estimate bounds a squared norm. Taking its square root
preserves the Pauli soundness error family after halving the exponent.

## References

Blueprint `rem:pauli-robustness-form`; the source states the squared bound at
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1868-1876`,
whereas `thm:pauli` bounds the unsquared norm.
-/



open MIPStarRE.QPBT

theorem solution {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {a b epsilon : ℝ}
    (ha : 1 ≤ a) (hepsilon : 0 ≤ epsilon) :
    Real.sqrt (_root_.MIPStarRE.QPBT.deltaQld a b epsilon P.m P.d P.q) ≤
      _root_.MIPStarRE.QPBT.deltaQld a (b / 2) epsilon P.m P.d P.q := by
  let degree : ℝ := ((P.m * P.d : ℕ) : ℝ)
  have hdegree : 1 ≤ degree :=
    Nat.one_le_cast.mpr (Nat.mul_pos P.one_le_m P.hd)
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hdegree0 : 0 ≤ degree := zero_le_one.trans hdegree
  have hprefactor : 1 ≤ a * degree ^ a :=
    one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow hdegree ha0)
  have hq : (0 : ℝ) ≤ P.q := Nat.cast_nonneg _
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hroot_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      (x + y + z) ^ (1 / 2 : ℝ) ≤
        x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) + z ^ (1 / 2 : ℝ) :=
    (Real.rpow_add_le_add_rpow (add_nonneg hx hy) hz (by norm_num) (by norm_num)).trans
      (add_le_add (Real.rpow_add_le_add_rpow hx hy (by norm_num) (by norm_num)) le_rfl)
  have hrate :
      (epsilon ^ b + (P.q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * degree))) ^ (1 / 2 : ℝ) ≤
        epsilon ^ (b / 2) + (P.q : ℝ) ^ (-(b / 2)) +
          (2 : ℝ) ^ (-((b / 2) * degree)) := by
    have h := hroot_sum (Real.rpow_nonneg hepsilon b) (Real.rpow_nonneg hq (-b))
      (Real.rpow_nonneg htwo (-(b * degree)))
    rw [← Real.rpow_mul hepsilon, ← Real.rpow_mul hq, ← Real.rpow_mul htwo] at h
    simpa only [div_eq_mul_inv, one_mul, neg_mul, mul_assoc, mul_comm, mul_left_comm] using h
  unfold _root_.MIPStarRE.QPBT.deltaQld
  simp only [Real.rpow_eq_pow, Real.sqrt_eq_rpow]
  change (a * degree ^ a *
      (epsilon ^ b + (P.q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * degree)))) ^ (1 / 2 : ℝ) ≤ _
  rw [Real.mul_rpow (zero_le_one.trans hprefactor) (by positivity)]
  exact mul_le_mul
    (Real.rpow_le_self_of_one_le hprefactor (by norm_num)) hrate
    (by positivity) (zero_le_one.trans hprefactor)
